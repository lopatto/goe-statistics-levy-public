module

public import Gaussian.ShortRangeOrientedCutoffWitnesses
public import Gaussian.ShortRangeUniformCutoffSafety
public import Gaussian.ShortRangeOriginalCutoffTail
public import Gaussian.ShortRangeDirectedCutoff
public import Gaussian.ShortRangeCutoffScaleInput

/-! The weighted energy tail applied to the original anchored entry and rank band. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal ContDiff

namespace LevyProbe

/-- Once the original regularity event gives the centered classical spacing, rigidity,
and the short-range force bound, one deterministic rank cut bounds the whole window of
a single anchored kernel entry. The numerators are uniform in the two ranks and the
time anchor. -/
theorem measure_shortRange_anchoredPowerTail_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n left right r R driftRadius outerLeft outerRight guard rankDistance : ℕ}
    (hrR : r ≤ R) (hRDrift : R ≤ driftRadius) (hR : 0 < R)
    {q U T : ℝ≥0} (hqU : q+U ≤ T)
    (X : Ω → DysonWindowPath n T) (hX : ∀ᵐ w ∂P, X w ∈ shortRangeDistinctParticlePaths n 0 T)
    (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (Y : Ω → DysonWindowPath n U) (hY : ∀ w, Y w ∈ shortRangeDistinctParticlePaths n 0 U)
    (hYE : ∀ᵐ w ∂P, Y w = dysonWindowLater hqU (X w-dysonWindowCommonRate n (center w)))
    (hPrefix : ∀ (s : ℝ≥0) (hs : s ≤ U), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (Y w)))
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s : ℝ≥0 => B i s w))
    (F reference : ℝ → Ω → Fin n → ℝ) (θ : ℝ → Ω → ℝ)
    (hFA : ∀ s : ℝ≥0, Measurable[ℱ s] (F s)) (hRefA : ∀ s : ℝ≥0, Measurable[ℱ s] (reference s))
    (hθA : ∀ s : ℝ≥0, Measurable[ℱ s] (θ s))
    (hFC : ∀ w, Continuous (fun s => F s w)) (hRefC : ∀ w, Continuous (fun s => reference s w))
    (hθC : ∀ w, Continuous (fun s => θ s w))
    {source target : Fin n} (I : ShortRangeOrientedCutoffWitnesses source target left right
      outerLeft outerRight driftRadius guard rankDistance)
    (good : Set Ω) {N W C E H J c halfWidth η σ : ℝ}
    (hN : 0 < N) (hW : 1 ≤ W) (hC : 0 < C) (hH : 0 ≤ H)
    (hc : 0 < c) (hη : 0 < η) (hσ : σ^2 = 2/N)
    {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hCutoff : ∀ {a d : ℝ}, 0 ≤ a → 0 < d → ∀ reverse : Bool,
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
        (∀ x ≤ -(a+d), ψ x = if reverse then -(a+d/2) else a+d/2) ∧
        (∀ x ≥ a+d, ψ x = if reverse then a+d/2 else -(a+d/2)) ∧
        (∀ x, |deriv ψ x| ≤ 1) ∧ (∀ x, |deriv (deriv ψ) x| ≤ Cψ/d) ∧
        (∀ x, |ψ x| ≤ |x|) ∧
        (∀ x, (if reverse then x ≤ 0 else 0 ≤ x) → ψ x ≤ 0) ∧
        ∀ {d x : ℝ}, 0 ≤ d → (if reverse then d ≤ x else x ≤ -d) → min d a ≤ ψ x)
    (hWidth : c*(R:ℝ)*W^2/N ≤ halfWidth)
    (hGuard : N*C*(halfWidth+(R:ℝ)/N+1/N+E) ≤ (guard:ℝ))
    (hDistance : N*C*(c*(R:ℝ)*W^2/N+E) ≤ (rankDistance:ℝ))
    (hError : 4*N*C*E ≤ (r:ℝ)) (hErrorSmall : E ≤ (R:ℝ)/N)
    (hWeightStep : C+2 ≤ 2*W) (hInitial : E ≤ (R:ℝ)*W/N)
    (hTime : (U:ℝ) ≤ 2*(R:ℝ)/N)
    (hFar : (4*C*(1+Real.log (n:ℝ))+H)/W ≤ J) :
    let x (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg U) (Y w) t
    (∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) U, ∀ i, x t w i = x 0 w i+
        σ*(B i t.toNNReal w-B i 0 w)+∫ s in (0:ℝ)..t,
          shortRangeAnchoredDrift (shortRangeIndexNeighbors left right driftRadius) N
            (x s w) (F s w) (θ s w) i) →
    (∀ᵐ w ∂P, w ∈ good → ∀ t ∈ Icc (0:ℝ) U,
      Monotone (x t w) ∧ Monotone (reference t w) ∧ reference t w I.anchor = 0 ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x t w i-reference t w i| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |reference t w i-reference t w j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference t w i-reference t w j|) ∧
      ∀ i : Fin n, I.leftGuard < i → i < I.rightGuard → |F t w i-θ t w| ≤ H) →
    P (good ∩ {w | ∃ t ∈ Icc (q:ℝ) ((q:ℝ)+(U:ℝ)),
      η < |shortRangeMeasurableParticleKernel left right R N⁻¹ target source (X w,((q:ℝ),t))|}) ≤
      ENNReal.ofReal (Real.exp (4*Real.exp 1+4+4*Cψ+2*J+1)/(Real.exp (c*W)*η^2)) := by
  intro x hSDE hGeometry
  have hRR : (0:ℝ) < R := by exact_mod_cast hR
  have hRone : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hWW : 0 < W := zero_lt_one.trans_le hW
  let ν := N/((R:ℝ)*W)
  let ramp := (R:ℝ)/N
  let distance := c*(R:ℝ)*W^2/N
  let K := Cψ/ramp
  have hν : 0 ≤ ν := by dsimp only [ν]; positivity
  have hRamp : 0 < ramp := div_pos hRR hN
  have hDist : 0 ≤ distance := by dsimp only [distance]; positivity
  have hWidth₀ : 0 ≤ halfWidth := hDist.trans hWidth
  have hK : 0 ≤ K := div_nonneg hCψ hRamp.le
  have hKC := shortRange_finiteSpeed_curvature_scale hN hRR (K:=K) (C:=Cψ) le_rfl
  obtain ⟨ψ,hψ,hPlateL,hPlateR,hDeriv,hCurv,hAbs,hSide,hWeight⟩ :=
    hCutoff hWidth₀ hRamp I.reverse
  have hBand (i : Fin n) (hl : I.leftGuard ≤ i) (hr : i ≤ I.rightGuard) :
      i.val ∈ Icc outerLeft outerRight := by
    have hLo := I.leftMargin
    have hHi := I.rightMargin
    change I.leftGuard.val ≤ i.val at hl
    change i.val ≤ I.rightGuard.val at hr
    exact ⟨by omega,by omega⟩
  have hGuardL : N*C*(halfWidth+ramp+1/N+E+0) ≤ (Nat.dist I.leftGuard.val I.anchor.val:ℝ) := by
    rw [I.leftDistance,add_zero]
    exact hGuard
  have hGuardR : N*C*(halfWidth+ramp+1/N+E+0) ≤ (Nat.dist I.rightGuard.val I.anchor.val:ℝ) := by
    rw [I.rightDistance,add_zero]
    exact hGuard
  have hTarget : N*C*(distance+E+0) ≤ (Nat.dist I.targetWitness.val I.anchor.val:ℝ) := by
    rw [I.targetDistance,add_zero]
    exact hDistance
  have hSource : N*C*(E+0) ≤ (Nat.dist I.sourceWitness.val I.anchor.val:ℝ) := by
    rw [I.sourceDistance,add_zero]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hDist) (mul_nonneg hN.le hC.le)).trans hDistance
  have hSafe := ae_shortRangeCutoffSafe_of_uniform_rank_geometry
    I.anchor I.leftGuard I.rightGuard source target I.targetWitness I.sourceWitness I.reverse
    x reference F θ good I.guardLeft I.guardRight hN hC hν hDist hAbs hSide
    (fun hd hy => hWeight hd hy)
    (hBand _ I.guardLeft I.guardRight) (hBand _ le_rfl (I.guardLeft.trans I.guardRight))
    (hBand _ (I.guardLeft.trans I.guardRight) le_rfl)
    (hBand _ I.targetInGuards.1 I.targetInGuards.2) (hBand _ I.sourceInGuards.1 I.sourceInGuards.2)
    hGuardL hGuardR hTarget hSource I.sourceOrder I.targetOrder
    (hGeometry.mono fun _ hw hg t ht => by
      obtain ⟨hMono,hRef,hZero,hRig,hUpper,hLower,hForce⟩ := hw hg t ht
      exact ⟨hMono,hRef,by rw [hZero,abs_zero],hRig,hUpper,hLower,hForce⟩)
  have hSmall := shortRange_finiteSpeed_small_weight_step
    (N:=N) (R:=(R:ℝ)) (W:=W) hN hRR hWW (slope:=C/N) (S:=C) le_rfl hErrorSmall hWeightStep
  have hTail := measure_shortRange_originalCutoffTail_le (P:=P) (ℱ:=ℱ) hrR hRDrift hqU
    X hX center Y hY hYE hPrefix hB hBC F reference θ hFA hRefA hθA hFC hRefC hθC
    source target I.leftGuard I.rightGuard I.leftInKernel I.rightInKernel I.leftMargin I.rightMargin
    good hψ (one_div_pos.mpr hN) hN hν hK (div_nonneg hC.le hN.le) hC hH hη hσ hSmall hError
    hPlateL hPlateR hDeriv hCurv hSDE
    (by simpa only [add_zero,min_eq_left hWidth] using hSafe)
  let Λ := 2*(R:ℝ)*(Real.exp 1*ν^2/N)+(ν^2/2+ν*K/2)*(2*(r:ℝ)/N)+
    ν*(2*(2*C)*(1+Real.log (n:ℝ))+H)+(ν^2+ν*K)/N
  have hn₀ : 1 ≤ n := by have := source.isLt; omega
  have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn₀)
  have hH' : 0 ≤ 2*(2*C)*(1+Real.log (n:ℝ))+H := by positivity
  have hJ : (2*(2*C)*(1+Real.log (n:ℝ))+H)/W ≤ J := by
    rw [show 2*(2*C) = 4*C by ring]
    exact hFar
  have hDrift : Λ*(U:ℝ) ≤ 4*Real.exp 1+4+4*Cψ+2*J :=
    shortRange_finiteSpeed_drift_mul_time_le hN hRone (by positivity) (by exact_mod_cast hrR) hW
      hK hCψ hKC hH' hJ hTime
  have hScale : ν*E ≤ 1 ∧ c*W ≤ ν*distance :=
    shortRange_finiteSpeed_weight_scale (L:=E) (p:=distance) hN hRR hWW hInitial le_rfl
  apply hTail.trans
  apply ENNReal.ofReal_le_ofReal
  rw [min_eq_left hWidth]
  change Real.exp (Λ*(U:ℝ))*Real.exp (ν*E)/(Real.exp (ν*distance)*η^2) ≤ _
  rw [← Real.exp_add]
  calc
    _ ≤ Real.exp (4*Real.exp 1+4+4*Cψ+2*J+1)/(Real.exp (ν*distance)*η^2) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (add_le_add hDrift hScale.1)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hScale.2) (sq_nonneg _))

end LevyProbe
