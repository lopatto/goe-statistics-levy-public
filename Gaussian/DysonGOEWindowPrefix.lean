module

public import Gaussian.DysonGOEWindowCoupling
public import Gaussian.DysonSolutionPrefix

/-! Restrict a coupled full trace window to the physical shortened horizon. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The same matrix and GOE starts and the same original Brownian signal
give the physical shorter window. Its selected solutions are exactly the
long coupling's prefixes, and both original endpoint laws are preserved. -/
theorem exists_dysonGOEWindowCoupling_prefix
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x₀ : Ω → Fin n → ℝ}
    {T U : ℝ≥0} (hUT : U ≤ T) {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hS : DysonGOEWindowCoupling P x₀ C S) :
    let h := NNReal.coe_le_coe.mpr hUT
    let D (w : Ω) := restrictDysonWindowPath h (C w)
    ∃ F : (Fin n → ℝ) × DysonWindowPath n U → DysonWindowPath n U,
      DysonGOEWindowCoupling P x₀ D F ∧
      ∀ p : (Fin n → ℝ) × DysonWindowPath n T,
        (p,S p) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T) →
        F (p.1,restrictDysonWindowPath h p.2) = restrictDysonWindowPath h (S p) := by
  intro h D
  obtain ⟨F,hF,hSelect⟩ := exists_measurable_dysonWindowSolutionMap n (NNReal.coe_nonneg U)
  have hEq (p : (Fin n → ℝ) × DysonWindowPath n T)
      (hp : (p,S p) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T)) :
      F (p.1,restrictDysonWindowPath h p.2) = restrictDysonWindowPath h (S p) := by
    have hPrefix := restrict_dysonWindowSolutionGraph (NNReal.coe_nonneg U) h hp
    have hChosen := hSelect (p.1,restrictDysonWindowPath h p.2)
      ⟨((p.1,restrictDysonWindowPath h p.2),restrictDysonWindowPath h (S p)),hPrefix,rfl⟩
    exact congrArg Prod.snd (injOn_fst_dysonWindowSolutionGraph n (NNReal.coe_nonneg U) hChosen hPrefix rfl)
  have hInd := hS.independent_starts_signal.comp measurable_id (measurable_restrictDysonWindowPath h)
  refine ⟨F,⟨hF,hSelect,hInd,?_,?_,?_⟩,hEq⟩
  · intro a ha
    filter_upwards [hS.solution ha] with p hp
    rw [show D p.1 = restrictDysonWindowPath h (C p.1) from rfl,
      hEq (dysonGOEInterpolatedStart x₀ a p,C p.1) hp]
    exact restrict_dysonWindowSolutionGraph (NNReal.coe_nonneg U) h hp
  · intro a ha t
    let t' : Icc (0:ℝ) (T:ℝ) := ⟨t.val,t.property.1,t.property.2.trans h⟩
    apply (hS.endpoint_law ha t').congr
    filter_upwards [hS.solution ha] with p hp
    have hMatch := hEq (dysonGOEInterpolatedStart x₀ a p,C p.1) hp
    refine Prod.ext ?_ ?_
    · rfl
    · exact congrArg (fun X : DysonWindowPath n U => X t) hMatch
  · intro t
    let t' : Icc (0:ℝ) (T:ℝ) := ⟨t.val,t.property.1,t.property.2.trans h⟩
    apply (hS.goe_endpoint_law t').congr
    have hZero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    filter_upwards [hS.solution hZero] with p hp
    have hMatch := hEq (dysonGOEInterpolatedStart x₀ 0 p,C p.1) hp
    change (F (ascendingGOEEigenvalue p.2,restrictDysonWindowPath h (C p.1))) t =
      (restrictDysonWindowPath h (S (ascendingGOEEigenvalue p.2,C p.1))) t
    simpa only [dysonGOEInterpolatedStart,dysonInterpolateInitial_zero] using
      congrArg (fun X : DysonWindowPath n U => X t) hMatch

end LevyProbe
