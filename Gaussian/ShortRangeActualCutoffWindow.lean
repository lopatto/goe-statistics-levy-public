module

public import Gaussian.ShortRangeAnchoredPowerTail
public import Gaussian.ShortRangeLaterSDEInputs

/-! The anchored tail on an actual deterministic window of the native shortened path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal ContDiff

namespace LevyProbe

/-- Restarting and re-centering the actual shortened SDE preserves the common rank
history. Both the reference geometry and the force restriction are inherited from the
original time parametrization. -/
theorem measure_shortRange_actualCutoffWindow_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    {n left right r R driftRadius outerLeft outerRight guard rankDistance : ℕ}
    (hrR : r ≤ R) (hRDrift : R ≤ driftRadius) (hR : 0 < R)
    {q U T : ℝ≥0} (hqU : q+U ≤ T)
    (X Wnoise F reference : Ω → DysonWindowPath n T) (hX : Measurable X)
    (z : Ω → Fin n → ℝ) (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (hCenter : Measurable center)
    (θ : ℝ → Ω → ℝ) (hθ : ∀ w, Continuous (fun t => θ t w))
    (hCenterFTC : ∀ᵐ w ∂P, ∀ a b : Icc (0:ℝ) (T:ℝ), center w b-center w a = ∫ t in a.val..b.val, θ t w)
    (B : Fin n → ℝ≥0 → Ω → ℝ) {N W C E H J c halfWidth η σ : ℝ}
    (hWnoise : ∀ᵐ w ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, Wnoise w t i = σ*B i t.val.toNNReal w)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (hActual : ∀ᵐ w ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
      (shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right driftRadius) N)
      (z w) (Wnoise w+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F w)) (X w) ∧
      ∀ t, Function.Injective (X w t))
    {source target : Fin n} (I : ShortRangeOrientedCutoffWitnesses source target left right
      outerLeft outerRight driftRadius guard rankDistance)
    (good : Set Ω) (hN : 0 < N) (hW : 1 ≤ W) (hC : 0 < C) (hH : 0 ≤ H)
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
    let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration P m hm
    (∀ i, IsFilteredPreBrownianReal ℱ (B i) P) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w))) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (center w)))) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F w))) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (reference w))) →
    (∀ s : ℝ≥0, Measurable[ℱ s] (θ s)) →
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      Monotone (X w t) ∧ Monotone (reference w t) ∧ reference w t I.anchor = 0 ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
        |X w t i-center w t-reference w t i| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |reference w t i-reference w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference w t i-reference w t j|) ∧
      ∀ i : Fin n, I.leftGuard < i → i < I.rightGuard → |F w t i-θ t.val w| ≤ H) →
    P (good ∩ {w | ∃ t ∈ Icc (q:ℝ) ((q:ℝ)+(U:ℝ)),
      η < |shortRangeMeasurableParticleKernel left right R N⁻¹ target source (X w,((q:ℝ),t))|}) ≤
      ENNReal.ofReal (Real.exp (4*Real.exp 1+4+4*Cψ+2*J+1)/(Real.exp (c*W)*η^2)) := by
  intro ℱ hB hXP hCP hFP hRP hθP hGeometry
  let ℱq := ℱ.comp (monotone_id.const_add q)
  let Bq (i : Fin n) (t : ℝ≥0) (w : Ω) := B i (q+t) w-B i q w
  let Fq (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F w) (t+(q:ℝ))
  let Rq (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (reference w) (t+(q:ℝ))
  let θq (t : ℝ) (w : Ω) := θ (t+(q:ℝ)) w
  obtain ⟨hBq,hBCq,hFq,hθq,hFCq,hθCq,Y,_,hYD,hYE,hYP,hSDE⟩ :=
    exists_shortRangeLater_recentered_SDE P m hm hqU (shortRangeIndexNeighbors left right driftRadius) N
      X Wnoise F hX z center hCenter θ hθ hCenterFTC B σ hWnoise hBC hActual hB hXP hCP hFP hθP
  have hRq : ∀ s : ℝ≥0, Measurable[ℱq s] (Rq s) := by
    intro s
    rw [Filtration.measurable_comp_iff]
    simpa only [Rq,NNReal.coe_add,add_comm (q:ℝ)] using
      measurable_extendDysonWindowPath_of_adapted_prefix reference hRP (q+s)
  have hRCq (w : Ω) : Continuous (fun t => Rq t w) :=
    (continuous_extendDysonWindowPath _ (reference w)).comp (continuous_id.add continuous_const)
  refine measure_shortRange_anchoredPowerTail_le (ℱ:=ℱq) hrR hRDrift hR hqU
    X (hActual.mono (fun _ h => h.2)) center Y hYD hYE hYP (B:=Bq) hBq hBCq
    Fq Rq θq hFq hRq hθq hFCq hRCq hθCq I good hN hW hC hH hc hη hσ hCψ
    hCutoff hWidth hGuard hDistance hError hErrorSmall hWeightStep hInitial hTime hFar hSDE ?_
  filter_upwards [hGeometry,hYE] with w hw hYeq hGood t ht
  have hqU' : (q:ℝ)+(U:ℝ) ≤ (T:ℝ) := by exact_mod_cast hqU
  let t₀ : Icc (0:ℝ) (T:ℝ) := ⟨t+(q:ℝ),add_nonneg ht.1 q.coe_nonneg,
    by linarith only [ht.2,hqU']⟩
  have hYt : extendDysonWindowPath (NNReal.coe_nonneg U) (Y w) t =
      fun i => X w t₀ i-center w t₀ := by
    rw [extendDysonWindowPath_of_mem _ _ ht,hYeq]
    rfl
  have hRt : Rq t w = reference w t₀ := extendDysonWindowPath_of_mem _ _ t₀.property
  have hFt : Fq t w = F w t₀ := extendDysonWindowPath_of_mem _ _ t₀.property
  rw [hYt,hRt,hFt]
  obtain ⟨hXt,hRef,hZero,hRig,hUpper,hLower,hForce⟩ := hw hGood t₀
  exact ⟨fun i j hij => sub_le_sub_right (hXt hij) _,hRef,hZero,hRig,hUpper,hLower,hForce⟩

end LevyProbe
