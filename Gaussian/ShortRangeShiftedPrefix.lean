module

public import Gaussian.DysonRankMeasurableDriver
public import Gaussian.DysonWindowCenteredMasked
public import Gaussian.ShortRangeParticleKernelMap

/-! Adapted path inputs for finite speed on deterministic later windows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Restrict to a window beginning at a deterministic observation date. -/
def dysonWindowLater {n : ℕ} {q U T : ℝ≥0} (h : q+U ≤ T) (X : DysonWindowPath n T) :
    DysonWindowPath n U :=
  X.comp ⟨fun t => ⟨t.val+(q:ℝ), add_nonneg t.property.1 q.coe_nonneg, by
    have h' : (q:ℝ)+(U:ℝ) ≤ (T:ℝ) := by exact_mod_cast h
    linarith only [h',t.property.2]⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

theorem continuous_dysonWindowLater {n : ℕ} {q U T : ℝ≥0} (h : q+U ≤ T) :
    Continuous (dysonWindowLater (n:=n) h) := by
  unfold dysonWindowLater
  exact ContinuousMap.continuous_precomp _

/-- The observation prefix of the later window is measurable in the deterministic shift of the
same filtration. In particular, this is the filtration of the restarted Brownian rank driver. -/
theorem measurable_dysonWindowLater_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {q U T : ℝ≥0} (h : q+U ≤ T) (X : Ω → DysonWindowPath n T)
    (hX : ∀ (u : ℝ≥0) (hu : u ≤ T), Measurable[ℱ u] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (X w)))
    (r : ℝ≥0) (hr : r ≤ U) :
    Measurable[(ℱ.comp (monotone_id.const_add q)) r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (dysonWindowLater h (X w))) := by
  have hqr : q+r ≤ T := (add_le_add_right hr q).trans h
  let Y (w : Ω) := restrictDysonWindowPath (NNReal.coe_le_coe.mpr hqr) (X w)
  have hY : Measurable[ℱ (q+r)] Y := hX (q+r) hqr
  have hEq (w : Ω) : restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (dysonWindowLater h (X w)) =
      dysonWindowLater (q:=q) (U:=r) (T:=q+r) le_rfl (Y w) := by
    apply ContinuousMap.ext
    intro t
    rfl
  simp_rw [hEq]
  rw [Filtration.measurable_comp_iff]
  exact (continuous_dysonWindowLater le_rfl).measurable.comp hY

/-- Uniform recentering by a scalar continuous path preserves the causal prefix observations. -/
theorem measurable_dysonWindow_sub_common_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (X C : Ω → DysonWindowPath n T)
    (hX : ∀ (u : ℝ≥0) (hu : u ≤ T), Measurable[ℱ u] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (X w)))
    (hC : ∀ (u : ℝ≥0) (hu : u ≤ T), Measurable[ℱ u] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (C w)))
    (u : ℝ≥0) (hu : u ≤ T) :
    Measurable[ℱ u] (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (X w-C w)) := by
  convert (hX u hu).sub (hC u hu) using 1
  funext w
  apply ContinuousMap.ext
  intro t
  rfl

/-- A globally Borel collision-free representative exists whenever the actual compact path
is collision-free almost surely. The replacement uses a fixed strictly ordered path. -/
theorem exists_measurable_shortRangeDistinct_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {a b : ℝ}
    (X : Ω → ShortRangeParticlePath n a b) (hX : Measurable X)
    (hDistinct : ∀ᵐ ω ∂P, X ω ∈ shortRangeDistinctParticlePaths n a b) :
    ∃ Y : Ω → ShortRangeParticlePath n a b,
      Measurable Y ∧ (∀ ω, Y ω ∈ shortRangeDistinctParticlePaths n a b) ∧ Y =ᵐ[P] X := by
  classical
  let V : ShortRangeParticlePath n a b := ContinuousMap.const _ (fun i : Fin n => (i.val:ℝ))
  have hV : V ∈ shortRangeDistinctParticlePaths n a b := by
    intro t i j h
    change (i.val:ℝ) = (j.val:ℝ) at h
    exact Fin.ext (by exact_mod_cast h)
  let S := {ω | X ω ∈ shortRangeDistinctParticlePaths n a b}
  let Y := S.piecewise X (fun _ => V)
  have hS : MeasurableSet S := (isOpen_shortRangeDistinctParticlePaths n a b).measurableSet.preimage hX
  refine ⟨Y,hX.piecewise hS measurable_const,?_,?_⟩
  · intro ω
    by_cases h : ω ∈ S
    · rw [show Y ω = X ω from Set.piecewise_eq_of_mem S X _ h]
      exact h
    · rw [show Y ω = V from Set.piecewise_eq_of_notMem S X _ h]
      exact hV
  · filter_upwards [hDistinct] with ω hω
    exact Set.piecewise_eq_of_mem S X _ hω

end LevyProbe
