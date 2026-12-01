module

public import Gaussian.ShortRangeLabelContinuation
public import Gaussian.ShortRangeMaskedInterpolationDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The shortened label derivative solves the same local equation and gives the endpoint
difference by the fundamental theorem of calculus. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- Every interior label in an open safe region has the exact forced derivative, even if the
continued family only solves the shortened equation on that region. -/
theorem exists_shortRangeMaskedInterpolation_derivative_of_open {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 ≤ N) {x₀ y₀ : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z F : I → DysonWindowPath n T} (hZ : Continuous Z) {S : Set I} (hS : IsOpen S)
    (hSol : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial a.val x₀ y₀) (B+dysonWindowSignalPrimitive hT (F a)) (Z a))
    (hSep : ∀ a ∈ S, ∀ t, StrictMono (Z a t))
    {a : I} (haS : a ∈ S) (ha : a.val ∈ Ioo (0:ℝ) 1) {F' : DysonWindowPath n T}
    (hF' : HasDerivAt (fun β : ℝ => F (projIcc 0 1 zero_le_one β)) F' a.val) :
    ∃ D : DysonWindowPath n T,
      HasDerivAt (fun β : ℝ => Z (projIcc 0 1 zero_le_one β)) D a.val ∧
      D ⟨0,left_mem_Icc.2 hT⟩ = x₀-y₀ ∧
      ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
        (extendDysonWindowPath hT (Z a) t) (extendDysonWindowPath hT (Z a) t))
        (extendDysonWindowPath hT F') (extendDysonWindowPath hT D) (Icc 0 T) := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hqa : q a.val = a := projIcc_of_mem _ a.property
  have hq : Continuous q := continuous_projIcc
  have hPre : IsOpen (q ⁻¹' S ∩ Ioo (0:ℝ) 1) := (hS.preimage hq).inter isOpen_Ioo
  have hA : a.val ∈ q ⁻¹' S ∩ Ioo (0:ℝ) 1 := ⟨by simpa only [mem_preimage,hqa] using haS,ha⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 (hPre.mem_nhds hA)
  let l := a.val-ε/2
  let r := a.val+ε/2
  have hlr : l ≤ r := by dsimp [l,r]; linarith only [hε]
  have haInner : a.val ∈ Ioo l r := by
    constructor <;> dsimp [l,r] <;> linarith only [hε]
  have hGood {β : ℝ} (hβ : β ∈ Icc l r) : β ∈ q ⁻¹' S ∩ Ioo (0:ℝ) 1 := by
    apply hBall
    change dist β a.val < ε
    rw [Real.dist_eq,abs_lt]
    obtain ⟨h₁,h₂⟩ := hβ
    dsimp [l,r] at h₁ h₂
    constructor <;> linarith only [h₁,h₂,hε]
  let p := projIcc l r hlr
  let Y (β : Icc l r) := Z (q β.val)
  let Q (β : Icc l r) := F (q β.val)
  have hY : Continuous Y := (hZ.comp hq).comp continuous_subtype_val
  have hSol' (β : Icc l r) : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial (β.val) x₀ y₀)
      (B+dysonWindowSignalPrimitive hT (Q β)) (Y β) := by
    have hb := (hGood β.property).2
    have h := hSol (q β.val) (hGood β.property).1
    rw [show (q β.val).val = β.val from congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hb))] at h
    exact h
  have hSep' (β : Icc l r) (t : Icc (0:ℝ) T) : StrictMono (Y β t) :=
    hSep (q β.val) (hGood β.property).1 t
  have hF'Eq (β : ℝ) (hβ : β ∈ Icc l r) : Q (p β) = F (q β) := by
    unfold p Q
    rw [projIcc_of_mem _ hβ]
  let a' : Icc l r := ⟨a.val,Ioo_subset_Icc_self haInner⟩
  have hForce : HasDerivWithinAt (fun β : ℝ => Q (p β)) F' (Icc l r) a'.val :=
    hF'.hasDerivWithinAt.congr hF'Eq (hF'Eq _ a'.property)
  obtain ⟨D,hD,hInit,hDiff⟩ := exists_shortRangeMaskedInterpolation_derivative hT J hJ hN hlr
    hY hSol' hSep' a' hForce
  have hNhd : Icc l r ∈ 𝓝 a.val := Icc_mem_nhds haInner.1 haInner.2
  have hEq : (fun β : ℝ => Z (q β)) =ᶠ[𝓝 a.val] (fun β : ℝ => Y (p β)) :=
    eventuallyEq_of_mem hNhd fun β hβ => by unfold Y p; rw [projIcc_of_mem _ hβ]
  refine ⟨D,(hD.hasDerivAt hNhd).congr_of_eventuallyEq hEq,hInit,?_⟩
  simpa only [Y,a',hqa] using hDiff

/-- A coordinate of a Lipschitz compact path family satisfies the label FTC with its
path-valued derivative wherever that derivative exists almost everywhere on the interval. -/
theorem integral_shortRangeLabelDerivative_eq {n : ℕ} {T : ℝ} {L : ℝ≥0}
    {Z : I → DysonWindowPath n T} (hZ : LipschitzWith L Z)
    (hDeriv : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1),
      DifferentiableAt ℝ (fun β : ℝ => Z (projIcc 0 1 zero_le_one β)) a)
    (t : Icc (0:ℝ) T) (i : Fin n) :
    let D := deriv (fun β : ℝ => Z (projIcc 0 1 zero_le_one β))
    IntervalIntegrable (fun a => D a t i) volume 0 1 ∧
      ∫ a in (0:ℝ)..1, D a t i = Z 1 t i-Z 0 t i := by
  intro D
  let q := projIcc (0:ℝ) 1 zero_le_one
  let f (a : ℝ) := Z (q a) t i
  have hLip : LipschitzOnWith L f (uIcc 0 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro a ha b hb
    rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at ha hb
    have hNorm : dist (q a) (q b) = dist a b := by
      rw [show q a = ⟨a,ha⟩ from projIcc_of_mem _ ha,
        show q b = ⟨b,hb⟩ from projIcc_of_mem _ hb]
      rfl
    have h := hZ.dist_le_mul (q a) (q b)
    rw [dist_eq_norm,hNorm] at h
    rw [dist_eq_norm]
    exact ((norm_le_pi_norm ((Z (q a)-Z (q b)) t) i).trans
      (ContinuousMap.norm_coe_le_norm (Z (q a)-Z (q b)) t)).trans h
  have hAC := hLip.absolutelyContinuousOnInterval
  let E : DysonWindowPath n T →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousMap.evalCLM ℝ t)
  have hEq : deriv f =ᵐ[volume.restrict (uIoc (0:ℝ) 1)] (fun a => D a t i) := by
    rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hDeriv] with a ha
    have h := E.hasFDerivAt.comp_hasDerivAt a ha.hasDerivAt
    exact h.deriv
  refine ⟨hAC.intervalIntegrable_deriv.congr_ae hEq,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hEq,hAC.integral_deriv_eq_sub]
  change Z (q 1) t i-Z (q 0) t i = Z 1 t i-Z 0 t i
  rw [show q 1 = (1:I) from projIcc_of_mem _ (1:I).property,
    show q 0 = (0:I) from projIcc_of_mem _ (0:I).property]

/-- Transfer full measure of safe subtype labels to the real interval used for differentiation. -/
theorem ae_projIcc_mem_of_ae_unitInterval {S : Set I} (hS : MeasurableSet S)
    (h : ∀ᵐ a : I, a ∈ S) :
    ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), projIcc 0 1 zero_le_one a ∈ S := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,← unitInterval.measurePreserving_coe.map_eq]
  have hq : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  apply (ae_map_iff unitInterval.measurePreserving_coe.measurable.aemeasurable
    (hS.preimage hq.measurable)).2
  filter_upwards [h] with a ha
  rwa [projIcc_of_mem zero_le_one a.property]

end LevyProbe
