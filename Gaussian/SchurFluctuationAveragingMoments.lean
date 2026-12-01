module

public import Gaussian.SchurWickConditioning
public import Gaussian.SchurFluctuationCovariance
public import Gaussian.SchurFluctuationDeletion
import Gaussian.GOEConditioning

/-! Exact diagonal and sharp off-diagonal second moments for Gaussian Schur
fluctuations. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The exact second moment of the masked fluctuation is its coefficient's
expected squared Frobenius norm times twice the squared row variance. -/
theorem integral_norm_sq_gaussianSchurFluctuation_eq_frobenius {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) :
    (∫ y, ‖gaussianSchurFluctuation y s i S E η‖^2 ∂(gaussianFrom u s)) =
      2*(s/(n : ℝ))^2*(∫ y, ∑ j, ∑ k, ‖excludedSchurCoefficient y i S E η j k‖^2
        ∂(gaussianFrom u s)) := by
  let A (y : UpperEntries n) := excludedSchurCoefficient y i S E η
  have hInt : Integrable (fun y => ‖gaussianSchurFluctuation y s i S E η‖^2)
      (gaussianFrom u s) := (memLp_gaussianSchurFluctuation u s i S E η hη).integrable_norm_pow'
  have h := integral_norm_sq_gaussianMinorRowCentered_eq_frobenius u hu i hs A
    (measurable_excludedSchurCoefficient i S · · E η hη.ne')
    (excludedSchurCoefficient_symmetric · i S E η)
  dsimp only at h
  simp_rw [show ∀ y, A (zeroSites y {i}) = A y from
    fun y => excludedSchurCoefficient_zeroRow y i S E η] at h
  exact h hInt

/-- The diagonal term in fluctuation averaging depends on the true minor's
unnormalized imaginary trace through the finite Ward identity. -/
theorem integral_norm_sq_gaussianSchurFluctuation_eq_minorWard {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∫ y, ‖gaussianSchurFluctuation y s i ∅ E η‖^2 ∂(gaussianFrom u s)) =
      2*(s/(n : ℝ))^2*(∫ y, (minorResolvent y i E η).trace.im/η ∂(gaussianFrom u s)) := by
  rw [integral_norm_sq_gaussianSchurFluctuation_eq_frobenius u hu hs i ∅ E η hη]
  simp_rw [excludedSchurCoefficient_empty _ i E η hη.ne',
    minorResolvent_sum_norm_sq_eq_trace_im_div_height _ i E η hη.ne']

/-- Removing a second site changes a centered Schur quadratic error by at most
the squared row variance times twice the inverse height squared in mean square. -/
theorem integral_norm_sq_gaussianSchurFluctuation_sub_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) (hij : i ≠ j)
    (E η : ℝ) (hη : 0 < η) :
    (∫ y, ‖gaussianSchurFluctuation y s i ∅ E η -
      gaussianSchurFluctuation y s i {j} E η‖^2 ∂(gaussianFrom u s)) ≤
      2*(s/(n : ℝ))^2*(η⁻¹)^2 := by
  let A (y : UpperEntries n) :=
    excludedSchurCoefficient y i ∅ E η - excludedSchurCoefficient y i {j} E η
  let X (y : UpperEntries n) :=
    gaussianSchurFluctuation y s i ∅ E η - gaussianSchurFluctuation y s i {j} E η
  let μ := gaussianFrom u s
  have hInt : Integrable (fun y => ‖X y‖^2) μ :=
    ((memLp_gaussianSchurFluctuation u s i ∅ E η hη).sub
      (memLp_gaussianSchurFluctuation u s i {j} E η hη)).integrable_norm_pow'
  have hA (k l : {k : Fin n // k ≠ i}) : Measurable (fun y => A y k l) :=
    (measurable_excludedSchurCoefficient i ∅ k l E η hη.ne').sub
      (measurable_excludedSchurCoefficient i {j} k l E η hη.ne')
  have hSym (y : UpperEntries n) (k l : {k : Fin n // k ≠ i}) :
      A y k l = A y l k := by
    simp only [A,Matrix.sub_apply,excludedSchurCoefficient_symmetric y i _ E η k l]
  have hZ (y : UpperEntries n) : A (zeroSites y {i}) = A y := by
    simp only [A,excludedSchurCoefficient_zeroRow]
  have hX (y : UpperEntries n) :
      realRowQuadraticForm (A y) (fun k => symmetricFill y i k) -
        ((s/(n : ℝ) : ℝ):ℂ)*(A y).trace = X y := by
    simp only [A,X,gaussianSchurFluctuation,Matrix.trace_sub,
      realRowQuadraticForm,Matrix.sub_mulVec,dotProduct_sub]
    ring
  have h := integral_norm_sq_gaussianMinorRowCentered_eq_frobenius u hu i hs A hA hSym
  dsimp only at h
  simp_rw [hZ,hX] at h
  change (∫ y, ‖X y‖^2 ∂μ) ≤ _
  rw [h hInt]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ _ : UpperEntries n, (η⁻¹)^2 ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall ?_)
      intro y
      exact sum_norm_excludedSchurCoefficient_sub_sq_le y i ⟨j,hij.symm⟩ E η hη
    _ = _ := by simp

/-- Distinct one-row errors have covariance at the sharper two-deletion scale. -/
theorem norm_integral_star_mul_gaussianSchurFluctuation_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) (hij : i ≠ j)
    (E η : ℝ) (hη : 0 < η) :
    ‖∫ y, star (gaussianSchurFluctuation y s i ∅ E η) *
      gaussianSchurFluctuation y s j ∅ E η ∂(gaussianFrom u s)‖ ≤
        2*(s/(n : ℝ))^2*(η⁻¹)^2 := by
  let X (y : UpperEntries n) :=
    gaussianSchurFluctuation y s i ∅ E η - gaussianSchurFluctuation y s i {j} E η
  let Y (y : UpperEntries n) :=
    gaussianSchurFluctuation y s j ∅ E η - gaussianSchurFluctuation y s j {i} E η
  let μ := gaussianFrom u s
  let B := 2*(s/(n : ℝ))^2*(η⁻¹)^2
  have hX : Integrable (fun y => ‖X y‖^2) μ :=
    ((memLp_gaussianSchurFluctuation u s i ∅ E η hη).sub
      (memLp_gaussianSchurFluctuation u s i {j} E η hη)).integrable_norm_pow'
  have hY : Integrable (fun y => ‖Y y‖^2) μ :=
    ((memLp_gaussianSchurFluctuation u s j ∅ E η hη).sub
      (memLp_gaussianSchurFluctuation u s j {i} E η hη)).integrable_norm_pow'
  have hXB : (∫ y, ‖X y‖^2 ∂μ) ≤ B :=
    integral_norm_sq_gaussianSchurFluctuation_sub_le u hu hs i j hij E η hη
  have hYB : (∫ y, ‖Y y‖^2 ∂μ) ≤ B :=
    integral_norm_sq_gaussianSchurFluctuation_sub_le u hu hs j i hij.symm E η hη
  rw [integral_star_mul_gaussianSchurFluctuation_eq_twoDeletion_difference u hu hs i j hij E η hη]
  change ‖∫ y, star (X y)*Y y ∂μ‖ ≤ B
  calc
    _ ≤ ∫ y, ‖star (X y)*Y y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖X y‖^2+‖Y y‖^2)/2 ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hX.add hY).div_const _) (Filter.Eventually.of_forall ?_)
      intro y
      change ‖star (X y)*Y y‖ ≤ (‖X y‖^2+‖Y y‖^2)/2
      rw [norm_mul,norm_star]
      nlinarith only [sq_nonneg (‖X y‖-‖Y y‖)]
    _ ≤ B := by
      rw [integral_div,integral_add hX hY]
      linarith only [hXB,hYB]

end LevyProbe
