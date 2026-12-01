module

public import Gaussian.AdditiveDriftWindowStability
public import Gaussian.DysonSolutionPrefix

/-! The global bounded-drift solution is a measurable and causal function of the input. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval NNReal

namespace LevyProbe

/-- A single solution map works for every initial vector and continuous additive signal.
It is globally Lipschitz for the product of the sup norms. -/
theorem exists_lipschitz_additiveDriftWindowSolutionMap {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L) :
    ∃ F : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T,
      LipschitzWith ⟨3*Real.exp ((K:ℝ)*T),by positivity⟩ F ∧
      ∀ p, AdditiveDriftWindowSolves hT R p.1 p.2 (F p) := by
  choose F hF using fun p : (Fin n → ℝ) × DysonWindowPath n T =>
    exists_additiveDriftWindowSolves hT hR hL p.1 p.2
  refine ⟨F,LipschitzWith.of_dist_le_mul ?_,hF⟩
  intro p q
  have hp : ‖p.1-q.1‖ ≤ dist p q := by
    rw [Prod.dist_eq,← dist_eq_norm]
    exact le_max_left _ _
  have hq : ‖p.2-q.2‖ ≤ dist p q := by
    rw [Prod.dist_eq,← dist_eq_norm]
    exact le_max_right _ _
  calc
    dist (F p) (F q) = ‖F p-F q‖ := dist_eq_norm _ _
    _ ≤ (‖p.1-q.1‖+2*‖p.2-q.2‖)*Real.exp ((K:ℝ)*T) := (hF p).norm_sub_le hR (hF q)
    _ ≤ (dist p q+2*dist p q)*Real.exp ((K:ℝ)*T) := by
      exact mul_le_mul_of_nonneg_right (add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num)))
        (Real.exp_nonneg _)
    _ = _ := by change _ = (3*Real.exp ((K:ℝ)*T))*dist p q; ring

/-- Restricting a solution and its signal to a shorter initial window leaves the integral
equation unchanged on that window. -/
theorem AdditiveDriftWindowSolves.restrict {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    {R : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ} {C X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hU.trans hUT) R z C X) :
    AdditiveDriftWindowSolves hU R z (restrictDysonWindowPath hUT C) (restrictDysonWindowPath hUT X) := by
  let hT := hU.trans hUT
  intro t
  let τ : Icc (0:ℝ) T := ⟨t.val,t.property.1,t.property.2.trans hUT⟩
  have hInt : (∫ v in (0:ℝ)..t.val,
      R (extendDysonWindowPath hU (restrictDysonWindowPath hUT X) v)) =
      ∫ v in (0:ℝ)..t.val, R (extendDysonWindowPath hT X v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le t.property.1] at hv
    have h₁ : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans t.property.2⟩
    have h₂ : v ∈ Icc 0 T := Icc_subset_Icc_right hUT h₁
    change R (extendDysonWindowPath hU (restrictDysonWindowPath hUT X) v) = R (extendDysonWindowPath hT X v)
    rw [extendDysonWindowPath_of_mem hU _ h₁,extendDysonWindowPath_of_mem hT _ h₂]
    rfl
  rw [hInt]
  exact hX τ

/-- The solution prefix is a measurable function of the starting state and the signal prefix.
The same prefix map works for every longer window and every solution on it. -/
theorem exists_measurable_additiveDriftWindowSolution_of_prefix {n : ℕ} {U : ℝ} (hU : 0 ≤ U)
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L) :
    ∃ F : (Fin n → ℝ) × DysonWindowPath n U → DysonWindowPath n U, Measurable F ∧
      ∀ {T : ℝ} (hUT : U ≤ T) {z : Fin n → ℝ} {C X : DysonWindowPath n T},
        AdditiveDriftWindowSolves (hU.trans hUT) R z C X →
        restrictDysonWindowPath hUT X = F (z,restrictDysonWindowPath hUT C) := by
  obtain ⟨F,hF,hSol⟩ := exists_lipschitz_additiveDriftWindowSolutionMap hU hR hL
  refine ⟨F,hF.continuous.measurable,?_⟩
  intro T hUT z C X hX
  exact (hX.restrict hU hUT).eq_of_same_input hR (hSol (z,restrictDysonWindowPath hUT C))

end LevyProbe
