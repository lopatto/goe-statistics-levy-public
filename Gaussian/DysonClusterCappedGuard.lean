module

public import Gaussian.DysonCappedObservation
public import Gaussian.DysonClusterContinuity
public import Gaussian.DysonWindowGapExit

/-! Closed configuration and time guards for stopped observations of a capped cluster. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- While these bounds hold, the cap is exact, the exterior drift is bounded,
and the radial barrier only sees its prescribed compact range. -/
def dysonClusterCappedConfig {n : ℕ} (A : Finset (Fin (n+1))) (γ ξ K U : ℝ) :
    Set (Fin (n+1) → ℝ) :=
  {x | (∀ i : Fin n, γ ≤ dysonAdjacentGap x i) ∧
    (∀ i : A, ∀ j : (Finset.univ \ A : Finset (Fin (n+1))), ξ ≤ |x i.val-x j.val|) ∧
    ‖x‖ ≤ K ∧ dysonClusterRadiusSq (fun i : A => x i.val) ≤ U}

theorem isClosed_dysonClusterCappedConfig {n : ℕ} (A : Finset (Fin (n+1))) (γ ξ K U : ℝ) :
    IsClosed (dysonClusterCappedConfig A γ ξ K U) := by
  let E : Set (Fin (n+1) → ℝ) := ⋂ i : Fin n, {x | γ ≤ dysonAdjacentGap x i}
  let F : Set (Fin (n+1) → ℝ) := ⋂ i : A, ⋂ j : (Finset.univ \ A : Finset (Fin (n+1))),
    {x | ξ ≤ |x i.val-x j.val|}
  let B : (Fin (n+1) → ℝ) → A → ℝ := fun x i => x i.val
  have hB : Continuous B := continuous_pi fun i : A => continuous_apply (i.val:Fin (n+1))
  have he : dysonClusterCappedConfig A γ ξ K U =
      E ∩ (F ∩ ({x | ‖x‖ ≤ K} ∩ {x | dysonClusterRadiusSq (B x) ≤ U})) := by
    ext x
    simp [dysonClusterCappedConfig,E,F,B]
  have hE : IsClosed E := isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply i.succ).sub (continuous_apply i.castSucc))
  have hF : IsClosed F := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (((continuous_apply i.val).sub (continuous_apply j.val)).abs)
  rw [he]
  exact hE.inter (hF.inter ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_dysonClusterRadiusSq.comp hB) continuous_const)))

/-- Keep the configuration guard only through the first closed adjacent-gap exit. -/
def dysonClusterCappedGuard {Ω : Type*} {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Finset (Fin (n+1))) (γ ξ K U : ℝ) (X : Ω → DysonWindowPath (n+1) T) (s : ℝ) : Set Ω :=
  {w | s ≤ dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) (X w) ∧
    extendDysonWindowPath hT (X w) s ∈ dysonClusterCappedConfig A γ ξ K U}

theorem isOpen_not_dysonClusterCappedGuard {Ω : Type*} {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Finset (Fin (n+1))) (γ ξ K U : ℝ) (X : Ω → DysonWindowPath (n+1) T) (w : Ω) :
    IsOpen {s : ℝ | w ∉ dysonClusterCappedGuard hT A γ ξ K U X s} := by
  let τ := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n γ) (X w)
  let C := dysonClusterCappedConfig A γ ξ K U
  change IsOpen ((Iic τ) ∩ (extendDysonWindowPath hT (X w)) ⁻¹' C)ᶜ
  exact (isClosed_Iic.inter ((isClosed_dysonClusterCappedConfig A γ ξ K U).preimage
    (continuous_extendDysonWindowPath hT (X w)))).isOpen_compl

theorem measurableSet_dysonClusterCappedGuard {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Finset (Fin (n+1))) (γ ξ K U : ℝ)
    {X : Ω → DysonWindowPath (n+1) T} (hX : Measurable X) (s : ℝ) :
    MeasurableSet (dysonClusterCappedGuard hT A γ ξ K U X s) := by
  have hA := isClosed_dysonAdjacentGapBadSet n γ
  have hτ := (measurable_dysonWindowFirstHit hT hA).comp hX
  have hX' := (ContinuousMap.measurable_eval (projIcc 0 T hT s)).comp hX
  exact (measurableSet_le measurable_const hτ).inter
    (hX' ((isClosed_dysonClusterCappedConfig A γ ξ K U).measurableSet))

theorem measurableSet_dysonClusterCappedGuard_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0} (A : Finset (Fin (n+1))) (γ ξ K U : ℝ)
    (X : Ω → DysonWindowPath (n+1) T)
    (hX : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w))) (s : ℝ≥0) :
    MeasurableSet[ℱ s] (dysonClusterCappedGuard (NNReal.coe_nonneg T) A γ ξ K U X s) := by
  have hτ := measurableSet_le_dysonWindowFirstHit_of_adapted_prefix
    (isClosed_dysonAdjacentGapBadSet n γ) X hX s
  have hX' := measurable_extendDysonWindowPath_of_adapted_prefix X hX s
  let _ : MeasurableSpace Ω := ℱ s
  exact hτ.inter (hX' ((isClosed_dysonClusterCappedConfig A γ ξ K U).measurableSet))

end LevyProbe
