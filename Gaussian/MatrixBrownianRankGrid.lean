module

public import Gaussian.GOESpectralProjectorNoise
public import Gaussian.MatrixBrownianDysonGrid
import TauCeti.Topology.Algebra.UnitaryGroup

/-! The exact independent Gaussian law of real Dyson rank noise on finite grids. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal Matrix RealInnerProductSpace

namespace LevyProbe

/-- The rank projector at a deterministic sample time in the matrix past. -/
def matrixBrownianRankTestAt {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n)
    (p : MatrixBrownianPast n t) : Herm ℝ n :=
  ascendingGOERankTest i (realUpperEntries (p ⟨s, hst⟩))

theorem measurable_matrixBrownianRankTestAt {n : ℕ} {s t : ℝ≥0}
    (hst : s ≤ t) (i : Fin n) : Measurable (matrixBrownianRankTestAt hst i) := by
  unfold matrixBrownianRankTestAt
  exact (measurable_ascendingGOERankTest i).comp
    ((measurable_realUpperEntries n).comp (measurable_pi_apply (⟨s, hst⟩ : Iic t)))

theorem norm_matrixBrownianRankTestAt {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n)
    (p : MatrixBrownianPast n t) : ‖matrixBrownianRankTestAt hst i p‖ = 1 :=
  norm_ascendingGOERankTest _ _

/-- `universalityperturbation2`: predictable rank noise on one deterministic interval. -/
def matrixBrownianRankIncrement {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  matrixBrownianLinearIncrement B H₀ s (t - s) (matrixBrownianRankTestAt le_rfl i) ω

/-- The canonical rank increments coincide with the diagonal increments in
the selected ordered orthogonal frame. -/
theorem matrixBrownianRankIncrement_eq_rotatedDiagonal {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) (i : Fin n) :
    matrixBrownianRankIncrement B H₀ s t ω i =
      matrixBrownianRotatedDiagonal B H₀ s t
        (fun p => (ascendingGOEFrame n (matrixBrownianPastUpper p))⁻¹) ω i := by
  unfold matrixBrownianRankIncrement matrixBrownianLinearIncrement
  rw [add_tsub_cancel_of_le hst]
  unfold matrixBrownianRankTestAt matrixBrownianRotatedDiagonal matrixBrownianPastUpper
  rw [inner_ascendingGOERankTest_eq_chosenDiagonal]
  simp [orthogonalConjugation_inv_apply, scaledGOEDiagonal, symmetricFill]

/-- `universalityperturbation2`: the rank observations on a finite deterministic
grid have independent Gaussian increments with covariance `2Δt/n`
in each rank. The frame at a repeated eigenvalue is the fixed measurable choice. -/
theorem hasLaw_matrixBrownianRankIncrement_grid_prefix {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) => matrixBrownianRankIncrement B H₀ (t j.val) (t (j.val + 1)) ω)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0
        (⟨2 * ↑(t (j.val + 1) - t j.val : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)) P := by
  let U (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
    (ascendingGOEFrame n (matrixBrownianPastUpper p))⁻¹
  have hU (j : ℕ) : Measurable (U j) :=
    ((measurable_ascendingGOEFrame n).comp measurable_matrixBrownianPastUpper).inv
  apply (hasLaw_matrixBrownianRotatedDiagonal_grid_prefix hB hInd H₀ t ht U hU m).congr
  exact ae_of_all _ fun ω => funext fun j => funext fun i =>
    matrixBrownianRankIncrement_eq_rotatedDiagonal B H₀ (ht (Nat.le_succ j.val)) ω i

end LevyProbe
