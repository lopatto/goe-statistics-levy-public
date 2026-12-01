module

public import Gaussian.DeformedShiftMixtureCharacteristic
public import Gaussian.GOESpectral
public import Gaussian.ShiftHelfferWeightedTrace

/-! Diagonalizing a random seed preserves every conditional Gaussian spectral characteristic function. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- Orthogonal diagonalization of a deterministic seed keeps the law of the
Gaussian-perturbed linear statistic. The diagonalizing basis is used only
pointwise in the seed, so no measurable choice of eigenvectors is required. -/
theorem map_shiftSpectralStatistic_gaussianFrom_diagonalEigenvalues
    {n : ℕ} (u : UpperEntries n) (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (gaussianFrom (diagonalEntries (eigenvalue u)) t).map (shiftSpectralStatistic f) =
      (gaussianFrom u t).map (shiftSpectralStatistic f) := by
  let U := (symmetricFill_isHermitian u).eigenvectorUnitary
  have h := gaussianFrom_map_orthogonalConjugation U (diagonalEntries (eigenvalue u)) t
  rw [orthogonalConjugation_diagonalEigenvalues] at h
  rw [← h, Measure.map_map (measurable_shiftSpectralStatistic hf) (orthogonalConjugation U).continuous.measurable]
  congr 1
  funext w
  simp only [Function.comp_apply,shiftSpectralStatistic,eigenvalue_orthogonalConjugation]

end LevyProbe
