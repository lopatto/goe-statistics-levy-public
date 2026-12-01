module

public import Gaussian.ShortRangeComparisonNativeAverage
public import Gaussian.ShortRangeComparisonActualEndpointEvent
public import Gaussian.ShortRangeEndpointDensityBounds
public import Gaussian.ShortRangeNoForceAveragePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise comparison for the native shortened finite kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace LevyProbe

universe u

/-- The original no-core-force case of LSY (3.93). The native
common rank Brownian particle equation, measured grid and oriented finite
speed give the same pointwise profile for every eligible source,
nearby observation row, and time in the short final window. -/
theorem exists_eventually_shortRangeComparison_native_endpoint
    {ω₁ ωℓ ωA ε₂ εB η ρlo ρhi floor cap rigidWide rigidFlat : ℝ}
    (hω₁ : 0 < ω₁) (hℓ : ω₁+3*η < ωℓ) (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1)
    (hε₂ : 0 < ε₂) (hε₂₀ : ω₁-ε₂ ≥ 9*ω₁/10) (hη : 0 < η) (hη₀ : η < 3*ω₁/5)
    (hη₁ : 2*η ≤ 1) (hηPower : 17*η ≤ ε₂/4) (hDecay : 2*ε₂ ≤ min (ω₁/5) (4*(ωℓ-ω₁)))
    (hB : 0 < εB) (hρlo : 0 < ρlo) (hρhi : 0 < ρhi) (hFloor : 0 < floor) (hCap : 0 < cap)
    (hRigidWide : 0 ≤ rigidWide) (hRigidFlat : 0 ≤ rigidFlat) (D : ℝ) :
    ∃ Kerror > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let core := ⌊N^ωA⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      let q := ENNReal.ofReal (N^(-(D+4)))
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m) (rank : Fin n → ℝ≥0 → Ω → ℝ)
        (_hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
        (_hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
          (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
        (_hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
          (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
        {b : ℝ≥0} (_hb : (b:ℝ) = 2*t₁)
        (path : Ω → DysonWindowPath n b) (_hPath : Measurable path)
        (r force reference : ℝ → Ω → Fin n → ℝ)
        (_hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
        (_hPrefix : ∀ (t : ℝ≥0) (ht : t ≤ b), Measurable[dysonAugmentedFiltration P m hm t]
          (fun ω => restrictDysonWindowPath (NNReal.coe_le_coe.mpr ht) (path ω)))
        (_hPathAE : ∀ᵐ ω ∂P, path ω ∈ shortRangeDistinctParticlePaths n 0 b)
        (left right center : Fin n) (_hCenter : center.val = (n-1)/2) (outerLeft outerRight : ℕ)
        (_hMaskLeft : left.val ≤ center.val-core) (_hMaskRight : center.val+core ≤ right.val)
        (_hOuterL : outerLeft+ell ≤ left.val) (_hOuterR : right.val+ell ≤ outerRight) (_hOuterN : outerRight < n)
        {ρ : ℝ≥0} (_hDensityLo : ρlo ≤ (ρ:ℝ)) (_hDensityHi : (ρ:ℝ) ≤ ρhi)
        (good : Set Ω) (_hGood : MeasurableSet good) (_hGoodP : P goodᶜ ≤ q),
        let Q := P
        let mesh := (N*(ρ:ℝ))⁻¹
        let cutoff := Real.toNNReal (N^ωℓ*mesh)
        let origin := -(center.val:ℝ)*mesh
        let position (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (path ω) t
        let σ := Real.sqrt (2*N⁻¹)
        let U (ω : Ω) := shortRangeRatePathKernel
          (shortRangeParticleRatePath left.val right.val ell N⁻¹ (path ω))
        let ζ (i a : Fin n) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t₁) ρ cutoff
          (flatParticleGrid origin mesh i-flatParticleGrid origin mesh a)
        (∀ ω ∈ good, ShortRangeComparisonNativeGood (path ω) (fun t => r t ω) (fun t => force t ω)
          (fun t => reference t ω) left right center outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat) →
        (∀ ω ∈ good, ∀ u t : ℝ≥0, u ≤ t → t ≤ b → ∀ i,
          position t ω i-position u ω i = σ*(rank i t ω-rank i u ω)+(∫ v in (u:ℝ)..t, r v ω i)) →
        ∃ event : Set Ω, MeasurableSet event ∧ event ⊆ good ∧
          Q eventᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
          ∀ ω ∈ event, ∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth →
          ∀ i : Fin n, Nat.dist i.val a.val ≤ ell/10 → ∀ T ∈ Icc (t₁-t₂) (t₁+t₂),
            |U ω 0 T i a-ζ i a| ≤ Kerror*N^(-ε₂/4)/(N*t₁) := by
  have hηLate : 3*η < ε₂/2 := by linarith only [hη,hηPower]
  have hℓ₁ : ω₁ < ωℓ := by linarith only [hℓ,hη]
  have hℓ₂ : ωℓ < 1 := (show ωℓ < ωA by linarith only [hA,hη]).trans hA₁
  have hε₂₁ : ε₂ < ω₁ := by linarith only [hω₁,hε₂₀]
  obtain ⟨KA,hKA,P₀,hP₀,T₀,hT₀,hAvg⟩ := exists_eventually_shortRangeComparison_native_averages
    hω₁ hℓ hA hA₁ hε₂ hε₂₀ hη hη₀ hη₁ hηLate hB hρlo hρhi hFloor hCap hRigidWide hRigidFlat (D+4)
  let highExp := Real.exp (2*ρhi*(Real.pi+1))
  let highClock := (ρhi/Real.pi)*(36*highExp+(8*Real.pi+2)*Real.exp (2*ρhi))
  let C₁ := (highClock+6*highExp*Real.pi⁻¹)/(Real.pi*ρlo)^2
  let C₂ := (ρhi/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*ρlo)^2
  let refPeak := 6*ρlo⁻¹*Real.exp (2*(Real.pi+1))/(Real.pi^2*ρlo)
  let K := 1+ρlo⁻¹+C₁+C₂+T₀+2*P₀+refPeak+3*KA
  let Kerror := 10*Real.pi*Real.sqrt 2*K^2*Real.sqrt 21+(8*K^2*(1+K)+8*K^2)
  have hC₁ : 0 ≤ C₁ := by unfold C₁ highClock highExp; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hRef : 0 ≤ refPeak := by unfold refPeak; positivity
  have hInv : 0 ≤ ρlo⁻¹ := inv_nonneg.mpr hρlo.le
  have hK : 1 ≤ K := by unfold K; linarith only [hInv,hC₁,hC₂,hRef,hKA,hP₀,hT₀]
  refine ⟨Kerror,by unfold Kerror; positivity,?_⟩
  have hClock := eventually_shortRangeComparison_native_physical_clock hω₁ hℓ₁ hℓ₂ hη hη₀ hρlo hρhi hRigidFlat
  have hMesh := eventually_shortRangeComparison_native_mesh hω₁ hℓ₁ hℓ₂ hη hη₀ hρlo hρhi hRigidFlat
  have hGuards := eventually_shortRangeComparison_endpoint_guards hε₂ hε₂₁ hℓ₁ hη.le hηLate
  filter_upwards [eventually_ge_atTop (2:ℕ),hAvg,hClock,hMesh,hGuards] with n hn hAvg hClock hMesh hGuards
  intro N ell core sourceWidth t₁ t₂ q Ω inst P instP m hm rank hRank hLaw hFresh
    b hb path hPath r force reference hParticle hPrefix hPathAE left right center hCenter outerLeft outerRight
    hMaskLeft hMaskRight hOuterL hOuterR hOuterN ρ hLo hHi good hGood hGoodP Q mesh cutoff origin position σ U ζ hInput hEq
  obtain ⟨hN,hG,_,hMesh₀,hCut,_,_,_,_,_,_,h₀,_,_,h₀₁,_,_,_,_,_,_,hCutTime,hCutClock,_⟩ := hClock hLo hHi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hEll,_⟩ := hMesh hLo hHi
  obtain ⟨hLarge,hGuard,hRadius⟩ := hGuards
  let G := N^η
  let s₀ := N^(3*ω₁/5-1)
  let first := N^(9*ω₁/10-1)
  let δ := min (ω₁/5) (4*(ωℓ-ω₁))
  let power := (first/t₁)^2+(N*t₁/(ell:ℝ))^4+(t₁/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)
  let Cavg := 9*(KA*G^9)^2
  let sources : Finset (Fin n) := Finset.univ.filter (fun a => Nat.dist a.val center.val ≤ sourceWidth)
  have hN₀ := zero_lt_one.trans hN
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have ht₂ : t₂ ≤ t₁ := mul_le_of_le_one_left ht₁.le (Real.rpow_le_one_of_one_le_of_nonpos hN.le (neg_nonpos.mpr hε₂.le))
  have hTime : t₁+t₂ ≤ 2*t₁ := by linarith only [ht₂]
  let hρ : 0 < ρ := hρlo.trans_le hLo
  have hFirst : 0 < first := h₀.trans_le h₀₁
  have hLimit := shortRange_no_force_average_power_bound hN hω₁ hℓ₁ hEll
  obtain ⟨hUpper,hLate⟩ := hAvg m hm rank hRank hLaw hFresh hb path hPath r force reference hParticle hPrefix hPathAE
    left right center hCenter outerLeft outerRight hMaskLeft hMaskRight hOuterL hOuterR hOuterN hLo hHi good hGood hGoodP hInput hEq
  have hDensity := shortRange_endpoint_density_constants_le hρlo hLo hHi
  have hRefK : 2*(P₀*G^2)+refPeak ≤ K*G^2 := by
    calc
      _ ≤ 2*(P₀*G^2)+refPeak*G^2 := add_le_add le_rfl (le_mul_of_one_le_right hRef (one_le_pow₀ hG))
      _ = (2*P₀+refPeak)*G^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K; linarith only [hInv,hC₁,hC₂,hT₀,hKA]) (by positivity)
  have hAvgK : Cavg ≤ K^2*G^18 := by
    have hk : 3*KA ≤ K := by unfold K; linarith only [hInv,hC₁,hC₂,hRef,hP₀,hT₀]
    calc
      _ = (3*KA)^2*G^18 := by unfold Cavg; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 2) (by positivity)
  have hSource (a : Fin n) : a ∈ sources ↔ Nat.dist a.val center.val ≤ sourceWidth := by simp [sources]
  have hEval (ω : Ω) (t : Icc (0:ℝ) (b:ℝ)) : position t.val ω = path ω t :=
    extendDysonWindowPath_of_mem _ (path ω) t.property
  obtain ⟨event,hEvent,hSub,hProb,hEnd⟩ := exists_shortRange_actual_endpoint_event_of_normalized_averages Q hn
    path hPath position left.val right.val ell sources origin hρ hCut hρlo hLo hε₂ hε₂₁ hLarge hη.le hηPower
    hDecay hK (show 0 ≤ G^3 by positivity) hGuard (show 0 ≤ P₀*G^2 by positivity) hT₀.le
    (show 0 ≤ P₀*G^2 by positivity) (show 0 ≤ Cavg by unfold Cavg; positivity)
    (show 0 ≤ power by unfold power; positivity) hLimit.2.2.2.2 (D := D) good hGood
    (fun ω hw => (hInput ω hw).distinct) (fun ω _ => hEval ω) hRadius hb.ge (hTime.trans hCutTime)
    ((mul_le_mul_of_nonneg_left hTime hρ.le).trans hCutClock)
    (by unfold K; linarith only [hC₁,hC₂,hRef,hP₀,hT₀,hKA])
    (hDensity.2.2.1.trans (by unfold K; linarith only [hInv,hC₂,hRef,hP₀,hT₀,hKA]))
    (hDensity.2.2.2.trans (by unfold K; linarith only [hInv,hC₁,hRef,hP₀,hT₀,hKA]))
    (by unfold K; linarith only [hInv,hC₁,hC₂,hRef,hP₀,hKA]) le_rfl
    (mul_le_mul_of_nonneg_right (by unfold K; linarith only [hInv,hC₁,hC₂,hRef,hP₀,hT₀,hKA]) (by positivity))
    hAvgK hRefK hGoodP
    (fun a ha i hi => by
      have hEq : Cavg*power/(N*t₁)^2 = (9*(KA*G^9)^2/(N*t₁)^2)*power := by unfold Cavg; ring
      rw [hEq]
      exact (hUpper a ((hSource a).mp ha)).1 i hi)
    (fun ω hw a ha i hi T hT u hu => (hLate ω hw a ((hSource a).mp ha) i hi T hT u hu).1)
    (fun ω hw a ha i hi T hT u hu => (hLate ω hw a ((hSource a).mp ha) i hi T hT u hu).2)
    (fun ω hw a ha => (hUpper a ((hSource a).mp ha)).2 ω hw)
  exact ⟨event,hEvent,hSub,hProb,fun ω hw a ha i hi T hT => hEnd ω hw a ((hSource a).mpr ha) i hi T hT⟩

end LevyProbe
