module

public import Gaussian.ShortRangeHomogeneousAverage
public import Gaussian.ShortRangeNativeDerivativeEnvelope
public import Gaussian.ShortRangeAlphaProbabilityBudget
public import Gaussian.ShortRangeAlphaEndpointPowers
public import Gaussian.ShortRangeIndexMaskBridges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original derivative and row estimates give a quantitative centered endpoint. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Filter MeasureTheory Set
open scoped BigOperators Matrix unitInterval Interval NNReal ENNReal

namespace LevyProbe

/-- This estimate uses the already chosen adapted shortened family and the
same continued label family as its path derivative. It transfers a
fixed-label kernel event with a polynomial tail to a joint estimate on
all observed ranks and times for the two actual centered full endpoints. -/
theorem exists_eventually_measure_shortRange_actualAlphaEndpoint
    {A Crough Csmall K Cgap row ξ ω₁ εcut εentry tailPower omitGain slackGain D Centry Cmid : ℝ}
    (hA : 0 ≤ A) (hRoughConst : 0 ≤ Crough) (hSmallConst : 0 ≤ Csmall) (hK : 0 ≤ K)
    (hGap : 0 < Cgap) (hRow : 0 ≤ row) (hEntryConst : 0 ≤ Centry) (hMidConst : 0 ≤ Cmid)
    (hNearGap : ξ < εcut) (hEntryGap : εcut+ξ < εentry) (hTailGap : A+3 < tailPower)
    (hOmitGain : 0 < omitGain) (hSlackGain : 0 < slackGain) :
    let failurePower := D+(A+3)+(1+slackGain)+3
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₁ := N^(ω₁-1)
      let entry := Centry*N^(-εentry)/(N*t₁)
      let mid := Cmid*N^(-εcut)
      let far := N^(-tailPower)
      let small := Csmall*N^ξ/N
      let rough := Crough*N^A
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        {T : ℝ≥0} (_hT₁ : (T:ℝ) ≤ 1) (left right k : ℕ) (_hk : 1 ≤ k) (ext : Finset (Fin n))
        {E ι : Type*} [MetricSpace E] [CompactSpace E] [Fintype ι]
        (times : C(E,Icc (0:ℝ) (T:ℝ))) (ranks : ι → Fin n)
        (near core : Finset (Fin n)) (_hSub : near ⊆ core) (_hCore : Disjoint core ext),
      (near.card:ℝ) ≤ 3*N^(ω₁+εcut) →
      ∀ (Q₀ : Matrix (Fin n) (Fin n) ℝ), (∀ i, (∑ j ∈ near, |Q₀ (ranks i) j|) ≤ row) →
      ∀ (common : Set Ω), MeasurableSet common → Q.real commonᶜ ≤ N^(-failurePower) →
      ∀ (d₀ : Ω → Fin n → ℝ), AEMeasurable d₀ Q →
      ∀ (X G Y : Ω × I → DysonWindowPath n T) (d : Ω × ℝ → DysonWindowPath n T)
        (ξforce : Ω × I → ℝ → Fin n → ℝ) (safe : Ω → Set I) (omission : ℝ),
      let hT := NNReal.coe_nonneg T
      let J := shortRangeIndexNeighbors (n:=n) left right k
      let gap := (1/(N*Cgap))*(k:ℝ)/2
      let Cbound (w : Ω) := (2*N⁻¹*N*(gap*gap)⁻¹)*‖d₀ w‖+K*N^(A+1)
      let Lip (w : Ω) : ℝ≥0 := ⟨‖d₀ w‖+(T:ℝ)*Cbound w,by
        have _hN : 0 ≤ N := Nat.cast_nonneg _
        dsimp only [Cbound]
        positivity⟩
      let Rate (f : DysonWindowPath n T) (t : ℝ) :=
        shortRangeMaskedComparisonRate J N (extendDysonWindowPath hT f t) (extendDysonWindowPath hT f t)
      Measurable d → 0 ≤ omission → (T:ℝ)*omission ≤ N^(-1-omitGain) →
      (∀ α : I, ∀ᵐ w ∂(Q.restrict common), α ∈ safe w ∧ G (w,α) = X (w,α)) →
      (∀ α : I, ∀ᵐ w ∂(Q.restrict common), ‖X (w,α)-Y (w,α)‖ ≤ (T:ℝ)*omission) →
      (∀ᵐ w ∂(Q.restrict common),
        (∀ j ∈ core, |d₀ w j| ≤ small) ∧ ∀ j, |d₀ w j| ≤ rough) →
      (∀ᵐ w ∂(Q.restrict common),
        (∀ᵐ α : I, α ∈ safe w) ∧ LipschitzWith (Lip w) (fun α => G (w,α)) ∧
        (∀ α ∈ safe w, ∀ t, StrictMono (G (w,α) t)) ∧
        (∀ α : I, ContinuousOn (ξforce (w,α)) (Ioc (0:ℝ) T) ∧ IntervalIntegrable (ξforce (w,α)) volume 0 T) ∧
        (∀ α : I, ∀ s i, i ∉ ext → ξforce (w,α) s i = 0) ∧
        (∀ α : I, ∀ s ∈ Ioc (0:ℝ) T, ‖ξforce (w,α) s‖ ≤ Cbound w) ∧
        (∀ α ∈ safe w, α.val ∈ Ioo (0:ℝ) 1 →
          HasDerivAt (fun b : ℝ => G (w,projIcc 0 1 zero_le_one b)) (d (w,α.val)) α.val ∧
          d (w,α.val) ⟨0,le_rfl,hT⟩ = d₀ w ∧
          ∀ q r : ℝ, 0 < q → r ≤ T →
            ShortRangeForcedSolutionOn (Rate (G (w,α))) (ξforce (w,α))
              (extendDysonWindowPath hT (d (w,α.val))) (Icc q r)) ∧
        ∀ t i, ∫ α in (0:ℝ)..1, d (w,α) t i = X (w,1) t i-X (w,0) t i) →
      ∀ (sectionGood : I → Set Ω), (∀ α : I, Q.real (sectionGood α)ᶜ ≤ N^(-failurePower)) →
      (∀ α : I, α.val ∈ Ioo (0:ℝ) 1 → ∀ w ∈ sectionGood α,
        ∃ U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ,
          ShortRangeKernelOn (Rate (X (w,α))) 0 T U ∧
          (∀ t i, ∀ j ∈ near, |U 0 (times t).val (ranks i) j-Q₀ (ranks i) j| ≤ entry) ∧
          (∀ t i, (∑ j ∈ core \ near, |U 0 (times t).val (ranks i) j|) ≤ mid) ∧
          ∀ t i, ∀ s ∈ Icc (0:ℝ) (times t).val, (∑ j ∈ Finset.univ \ core, |U s (times t).val (ranks i) j|) ≤ far) →
      Q.real {w | N^(-1-c) <
        ‖shortRangeRankTimeProjection times ranks (Y (w,1)-Y (w,0))-
          shortRangeHomogeneousTarget near Q₀ ranks (d₀ w)‖} ≤ N^(-D) := by
  intro failurePower
  let forceConst := 8*Cgap^2*Crough+K
  let envelopeConst := (1+row)*Crough+forceConst+1
  let envelopePower := A+3
  let slackPower := 1+slackGain
  have hForceConst : 0 ≤ forceConst := by unfold forceConst; positivity
  have hSlackPower : 0 ≤ slackPower := by unfold slackPower; positivity
  obtain ⟨c,hc,hScalar⟩ := exists_eventually_shortRange_alphaEndpoint_error_power
    (ω₁:=ω₁) (Ccount:=3) (Cfar:=1) (Cforce:=forceConst) (Comission:=1) (τ₁:=1)
    hNearGap hEntryGap hTailGap hOmitGain hSlackGain (by norm_num)
    (by norm_num) hEntryConst hMidConst (by norm_num) hSmallConst hRoughConst hForceConst (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hScalar,
    eventually_shortRangeConstant_le_nat_rpow envelopeConst (zero_lt_one : (0:ℝ) < 1)]
    with n hn hScalar hConst
  intro N t₁ entry mid far small rough Ω _ Q _ T hT₁ left right k hk ext E ι _ _ _
    times ranks near core hSub hCore hCount Q₀ hQ₀ common hCommon hGood d₀ hMeasD₀ X G Y d ξforce safe
    omission hT J gap Cbound Lip Rate hd hOmit hOmitStrong hAgree hApprox hDisplacement hVariation
    sectionGood hSec hKernel
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hClock : 1*N^ω₁ ≤ N*t₁ := by
    rw [one_mul]
    change N^ω₁ ≤ N*N^(ω₁-1)
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show (1:ℝ)+(ω₁-1)=ω₁ by ring]
  let envelope := envelopeConst*N^(A+2)
  let force := forceConst*N^(A+2)
  let slack := N^(-slackPower)
  let failure := N^(-failurePower)
  have hSlack : 0 < slack := Real.rpow_pos_of_pos hN _
  have hForce : 0 ≤ force := by unfold force; positivity
  have hSmall : 0 ≤ small := by unfold small; positivity
  have hRough : 0 ≤ rough := by unfold rough; positivity
  have hEntry : 0 ≤ entry := by unfold entry; positivity
  have hMid : 0 ≤ mid := by unfold mid; positivity
  have hFar : 0 ≤ far := by unfold far; positivity
  have hEnvelope : 0 < envelope := by unfold envelope envelopeConst; positivity
  have hEnvPower : envelope ≤ N^envelopePower := calc
    _ ≤ N*N^(A+2) := mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using hConst) (Real.rpow_nonneg hN.le _)
    _ = N^(1:ℝ)*N^(A+2) := by rw [Real.rpow_one]
    _ = _ := by unfold envelopePower; rw [← Real.rpow_add hN]; congr 1; ring
  have hSmallPower : N^A ≤ N^(A+2) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hOnePower : 1 ≤ N^(A+2) := Real.one_le_rpow hN₁ (by linarith)
  have hEnvBound : rough+(T:ℝ)*force+row*rough ≤ envelope := by
    have hR : rough ≤ Crough*N^(A+2) := mul_le_mul_of_nonneg_left hSmallPower hRoughConst
    have hF := mul_le_of_le_one_left hForce hT₁
    have hRow' := mul_le_mul_of_nonneg_left hR hRow
    refine (add_le_add (add_le_add hR hF) hRow').trans ?_
    unfold envelope envelopeConst force
    nlinarith only [hOnePower]
  have hSym : ∀ i j, j ∈ J i ↔ i ∈ J j := shortRangeIndexNeighbors_symmetric left right k
  have hClose : ∀ᵐ w ∂(Q.restrict common),
      ‖Y (w,0)-G (w,0)‖ ≤ (T:ℝ)*omission ∧ ‖Y (w,1)-G (w,1)‖ ≤ (T:ℝ)*omission := by
    filter_upwards [hAgree 0,hAgree 1,hApprox 0,hApprox 1] with w h0 h1 hA₀ hA₁
    rw [h0.2,h1.2,norm_sub_rev (Y (w,0)),norm_sub_rev (Y (w,1))]
    exact ⟨hA₀,hA₁⟩
  have hData : ∀ᵐ w ∂(Q.restrict common),
      LipschitzWith (Lip w) (fun α : I => G (w,α)) ∧ (∀ᵐ α : I, α ∈ safe w) ∧
      (∀ t i, ∫ α in (0:ℝ)..1, d (w,α) t i = G (w,1) t i-G (w,0) t i) ∧
      ((Lip w:ℝ)+‖shortRangeHomogeneousTarget (K:=E) near Q₀ ranks (d₀ w)‖ ≤ envelope) ∧
      (∀ j ∈ core, |d₀ w j| ≤ small) ∧ (∀ j, |d₀ w j| ≤ rough) ∧
      ∀ α ∈ safe w, α.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => G (w,projIcc 0 1 zero_le_one b)) (d (w,α.val)) α.val ∧
        d (w,α.val) ⟨0,le_rfl,hT⟩ = d₀ w ∧ (∀ t, StrictMono (G (w,α) t)) ∧
        ContinuousOn (ξforce (w,α)) (Ioc (0:ℝ) T) ∧ IntervalIntegrable (ξforce (w,α)) volume 0 T ∧
        (∀ s ∈ Ioc (0:ℝ) T, ∀ j ∈ core, ξforce (w,α) s j = 0) ∧
        (∀ s ∈ Ioc (0:ℝ) T, ∀ j ∉ core, |ξforce (w,α) s j| ≤ force) ∧
        ∀ q r : ℝ, 0 < q → r ≤ T →
          ShortRangeForcedSolutionOn (Rate (G (w,α))) (ξforce (w,α))
            (extendDysonWindowPath hT (d (w,α.val))) (Icc q r) := by
    filter_upwards [hVariation,hDisplacement,hAgree 0,hAgree 1] with w hV hdV hZeroAgree hOneAgree
    obtain ⟨hFull,hLip,hOrder,hInt,hZero,hNorm,hDer,hFTC⟩ := hV
    obtain ⟨hNear,hGlobal⟩ := hdV
    have hNormD : ‖d₀ w‖ ≤ rough := (pi_norm_le_iff_of_nonneg hRough).2 hGlobal
    have hBound : Cbound w ≤ force := shortRange_native_derivativeEnvelope_le hN₁ hGap
      (by exact_mod_cast hk) hRoughConst hK hNormD le_rfl
    have hTarget := norm_shortRangeHomogeneousTarget_le (K:=E) near Q₀ ranks (d₀ w) hRow hQ₀
    refine ⟨hLip,hFull,fun t i => by rw [hZeroAgree.2,hOneAgree.2]; exact hFTC t i,?_,hNear,hGlobal,?_⟩
    · change ‖d₀ w‖+(T:ℝ)*Cbound w+‖shortRangeHomogeneousTarget (K:=E) near Q₀ ranks (d₀ w)‖ ≤ envelope
      exact (add_le_add (add_le_add hNormD (mul_le_mul_of_nonneg_left hBound hT))
        (hTarget.trans (mul_le_mul_of_nonneg_left hNormD hRow))).trans hEnvBound
    · intro α hα hInterior
      obtain ⟨hDiff,hInit,hODE⟩ := hDer α hα hInterior
      refine ⟨hDiff,hInit,hOrder α hα,(hInt α).1,(hInt α).2,?_,?_,hODE⟩
      · exact fun s _ j hj => hZero α s j (Finset.disjoint_left.1 hCore hj)
      · exact fun s hs j _ => (norm_le_pi_norm (ξforce (w,α) s) j).trans ((hNorm α s hs).trans hBound)
  have hGood' : Q commonᶜ ≤ ENNReal.ofReal failure := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q commonᶜ)]
    exact ENNReal.ofReal_le_ofReal hGood
  have hSec' (α : I) : Q (sectionGood α)ᶜ ≤ ENNReal.ofReal failure := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q (sectionGood α)ᶜ)]
    exact ENNReal.ofReal_le_ofReal (hSec α)
  have hResult :=
    measure_shortRangeCenteredHomogeneous_error_le_of_sections Q hT times ranks J hSym N near core hSub Q₀
      hMeasD₀ hd (fun w => Y (w,0)) (fun w => Y (w,1)) common hCommon hGood'
      hSmall hRough hEntry hMid hFar hForce hSlack hEnvelope hData hAgree hClose sectionGood hSec' hKernel
  have hPower := shortRange_alphaAverage_power_failure (D:=D) (envelopePower:=envelopePower)
    (slackPower:=slackPower) hN₂ (by unfold envelopePower; linarith) hSlackPower
    hEnvelope hEnvPower (le_refl slack) (le_refl (ENNReal.ofReal failure)) (le_refl (ENNReal.ofReal failure))
  have hScalar' := hScalar T t₁ near.card entry mid far small rough force omission hT hT₁ hClock
    (Nat.cast_nonneg _) hEntry hMid hFar hSmall hRough hForce hCount le_rfl le_rfl
    (by rw [one_mul]) le_rfl le_rfl le_rfl (by simpa only [one_mul] using hOmitStrong)
  have hThresh : (T:ℝ)*omission+(T:ℝ)*omission+
      ((T:ℝ)*(far*force)+((near.card:ℝ)*entry*small+mid*small+far*rough)+slack) ≤ N^(-1-c) := by
    have hSlackEq : slack = N^(-1-slackGain) := by unfold slack slackPower; congr 1; ring
    rw [hSlackEq]
    linarith only [hScalar']
  have hFinal := (measure_mono
    (show {w | N^(-1-c) < ‖shortRangeRankTimeProjection times ranks (Y (w,1)-Y (w,0))-
        shortRangeHomogeneousTarget near Q₀ ranks (d₀ w)‖} ⊆ _ from
      fun w hw => hThresh.trans_lt hw)).trans (hResult.trans hPower)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinal).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hN.le _))

end LevyProbe
