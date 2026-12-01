module

public import Gaussian.DysonWindowBrownianSignal
public import Gaussian.BrownianIndependentVectorIncrements

/-! Measurable compact-window versions of a standard Brownian vector. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- A Brownian vector gives an everywhere measurable continuous-path
representative on every deterministic compact interval. These representatives
agree with all original time coordinates simultaneously, almost surely. -/
theorem exists_brownianDysonWindowSignal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (T : ℝ≥0) (a : ℝ) :
    ∃ C : Ω → DysonWindowPath n T, Measurable C ∧
      ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = a • (fun i => B i t.val.toNNReal ω) := by
  have hEval (t : ℝ≥0) : AEMeasurable (fun ω (i : Fin n) => B i t ω) P :=
    aemeasurable_pi_iff.2 fun i => (hB i).aemeasurable t
  have hCont : ∀ᵐ ω ∂P, Continuous (fun t (i : Fin n) => B i t ω) := by
    filter_upwards [ae_all_iff.2 fun i => (hB i).cont] with ω hω
    exact continuous_pi hω
  exact exists_measurable_dysonWindowSignal hEval hCont a T

/-- A finite standard Brownian vector starts at the zero array almost surely. -/
theorem ae_independentBrownian_vector_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P) :
    ∀ᵐ ω ∂P, (fun i => B i 0 ω) = 0 := by
  filter_upwards [ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero] with ω hω
  exact funext hω

end LevyProbe
