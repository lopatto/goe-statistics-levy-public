module

public import Gaussian.DysonWindowFullPathDerivative
public import Gaussian.DysonShortRangeKernel

/-! Sup-norm contraction of the full Dyson label derivative. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace LevyProbe

/-- LSY (3.68) before any probabilistic polynomial bound: the full path label
derivative has sup norm at most the sup norm of the difference of the two starts. -/
theorem exists_fullDysonWindowInterpolation_pathDerivative_bounded
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x y : Fin n → ℝ} {C : DysonWindowPath n T} {Z : I → DysonWindowPath n T}
    (hZ : Continuous Z)
    (hG : ∀ α, ((dysonInterpolateInitial α.val x y,C),Z α) ∈ dysonWindowSolutionGraph n hT)
    (α : I) :
    ∃ D : DysonWindowPath n T,
      HasDerivWithinAt (fun β : ℝ => Z (projIcc 0 1 zero_le_one β)) D (Icc 0 1) α.val ∧
      ‖D‖ ≤ ‖x-y‖ := by
  obtain ⟨D,hD,hD₀,hSol⟩ := exists_fullDysonWindowInterpolation_pathDerivative hT hZ hG α
  refine ⟨D,hD,?_⟩
  let z := extendDysonWindowPath hT (Z α)
  let rate (t : ℝ) := dysonComparisonRate (z t) (z t)
  have hPath := (hG α).2
  obtain ⟨U,hU,_⟩ := hPath.exists_shortRangeKernel_difference hT hPath
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hCS : ShortRangeSolutionOn rate (fun t => (U 0 t).mulVec (x-y)) (Icc 0 T) :=
    hU.solution_mulVec h₀ (x-y)
  have hSym (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : rate t i j = rate t j i :=
    dysonComparisonRate_comm _ _ i j
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin n) : 0 ≤ rate t i j :=
    dysonComparisonRate_nonneg (hPath.strictMono t ht).monotone (hPath.strictMono t ht).monotone i j
  have hStart : extendDysonWindowPath hT D 0 = (U 0 0).mulVec (x-y) := by
    rw [extendDysonWindowPath_of_mem hT D h₀,hD₀,hU.initial 0 h₀,Matrix.one_mulVec]
  have hEq := ShortRangeSolutionOn.eqOn_of_eq_left hT hSol hCS hSym hPos hStart
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  have h := hEq t.property
  rw [extendDysonWindowPath_of_mem hT D t.property] at h
  rw [h]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  exact hU.abs_mulVec_le hSym hPos h₀ t.property
    (fun j => (show |(x-y) j| ≤ ‖x-y‖ from norm_le_pi_norm (x-y) j)) i

end LevyProbe
