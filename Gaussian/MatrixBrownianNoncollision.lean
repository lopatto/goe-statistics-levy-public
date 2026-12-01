module

public import Gaussian.MatrixBrownianDyadicGrid
public import Gaussian.MatrixBrownianNoncollisionPositive

/-! Positive-time noncollision of the real matrix Brownian motion without grid hypotheses. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The real matrix Brownian motion from an arbitrary deterministic real symmetric matrix has
simple spectrum simultaneously at every positive time. -/
theorem ae_matrixBrownian_simple_positive {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x₀ : UpperEntries n) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let X (u : ℝ≥0) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
    ∀ᵐ ω ∂P, ∀ u > 0, StrictMono (ascendingGOEEigenvalue (X u ω)) := by
  intro H₀ X
  have hFinite : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ u ∈ Ioc (0 : ℝ≥0) (T : ℝ≥0),
      StrictMono (ascendingGOEEigenvalue (X u ω)) := ae_all_iff.2 fun T =>
    ae_matrixBrownian_simpleOn_positive_of_grid hB hInd x₀ T (matrixBrownianDyadicTime T) (fun k => 2^k)
      (monotone_matrixBrownianDyadicTime T) (matrixBrownianDyadicTime_zero T)
      (matrixBrownianDyadicTime_last T) (eventually_matrixBrownianDyadicTime_mesh_le T)
  filter_upwards [hFinite] with ω hω
  intro u hu
  obtain ⟨T, hT⟩ := exists_nat_ge u
  exact hω T u ⟨hu, hT⟩

end LevyProbe
