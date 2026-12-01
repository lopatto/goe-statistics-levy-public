module

public import Gaussian.DysonLogLinearGrid

/-! Measurable predictable coefficient tests for the real Dyson log expansion. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Rigidity

namespace LevyProbe

private theorem measurable_realHermOfPair (n : ℕ) :
    Measurable (Herm.ofPair : UpperEntries n → Herm ℝ n) :=
  Herm.measurable_ofPair (𝕜 := ℝ) n

private theorem measurable_diagonalEntries (n : ℕ) :
    Measurable (diagonalEntries : (Fin n → ℝ) → UpperEntries n) := by
  refine Measurable.of_eval fun q => ?_
  by_cases h : q.val.1 = q.val.2
  · simpa only [diagonalEntries, ite_eq_left h] using
      (measurable_pi_apply q.val.1 : Measurable (fun a : Fin n → ℝ => a q.val.1))
  · simpa only [diagonalEntries, ite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))

private theorem measurable_joint_orthogonalConjugation (n : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × UpperEntries n =>
      orthogonalConjugation p.1 p.2) :=
  (continuous_joint_orthogonalConjugation n).measurable

/-- The ambient log-gradient trace test is jointly measurable in its frame and diagonal weights. -/
theorem measurable_joint_dysonLogLinearTest (n : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) =>
      dysonLogLinearTest p.1 p.2) := by
  let O := Matrix.orthogonalGroup (Fin n) ℝ
  let D := Fin n → ℝ
  let pair (p : O × D) : O × UpperEntries n := (p.1, diagonalEntries p.2)
  have hPair : Measurable pair :=
    measurable_fst.prodMk ((measurable_diagonalEntries n).comp measurable_snd)
  have hConj : Measurable (fun p : O × D => orthogonalConjugation (pair p).1 (pair p).2) :=
    (measurable_joint_orthogonalConjugation n).comp hPair
  unfold dysonLogLinearTest
  exact (measurable_realHermOfPair n).comp hConj

end LevyProbe
