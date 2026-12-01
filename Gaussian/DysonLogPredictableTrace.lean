module

public import Gaussian.DysonLogCoefficients

/-! Predictable measurability of the real Dyson log trace test. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Rigidity

namespace LevyProbe

/-- A measurable random frame and weight pair produces a measurable ambient log trace test. -/
theorem measurable_dysonLogLinearTest_of_pair {n : ℕ} {X : Type*} [MeasurableSpace X]
    {f : X → Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ)} (hf : Measurable f) :
    Measurable (fun p => dysonLogLinearTest (f p).1 (f p).2) := by
  let test (x : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ)) : Herm ℝ n :=
    dysonLogLinearTest x.1 x.2
  have ht : Measurable test := measurable_joint_dysonLogLinearTest n
  exact Measurable.comp (g := test) (f := f) ht hf

/-- Separately measurable predictable frame and weight functions give a measurable trace test. -/
theorem measurable_dysonLogLinearTest {n : ℕ} {X : Type*} [MeasurableSpace X]
    {U : X → Matrix.orthogonalGroup (Fin n) ℝ} {c : X → Fin n → ℝ}
    (hU : Measurable U) (hc : Measurable c) :
    Measurable (fun p => dysonLogLinearTest (U p) (c p)) := by
  let f (p : X) : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) := (U p, c p)
  have hf : Measurable f := Measurable.prodMk (f := U) (g := c) hU hc
  exact measurable_dysonLogLinearTest_of_pair (f := f) hf

end LevyProbe
