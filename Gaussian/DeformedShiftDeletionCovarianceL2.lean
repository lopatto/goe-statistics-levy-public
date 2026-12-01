module

public import Gaussian.DeformedShiftCovarianceEnvelope
public import Gaussian.ShiftCenteredSecondMoment

/-! The same actual holomorphic deletion kernel can be bounded by a
square-normalized tilt instead of a pointwise unit tilt. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The global rank bound survives ensemble centering. -/
theorem norm_centered_deformedShiftDeletionTrace_le_rank
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) (w : UpperEntries n) :
    ‖deformedShiftDeletionTrace i z w-(∫ v, deformedShiftDeletionTrace i z v ∂μ)‖ ≤ 4/|z.im| := by
  let D := deformedShiftDeletionTrace i z
  have hD : ‖∫ v, D v ∂μ‖ ≤ 2/|z.im| := by
    refine (norm_integral_le_of_norm_le (integrable_const (2/|z.im|))
      (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_deformedShiftDeletionTrace_le i hz w) hD).trans_eq (by ring))

/-- Cauchy–Schwarz with a square-normalized sample weight preserves
the square root of the actual deletion variance. -/
theorem norm_deformedShiftComplexDeletionCovariance_le_sqrt_of_squareNormalized
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : MemLp W 2 μ)
    (hW₂ : (∫ w, ‖W w‖^2 ∂μ) ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) :
    let D := deformedShiftDeletionTrace i z
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤
      Real.sqrt (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) := by
  intro D
  let X (w : UpperEntries n) := D w-(∫ v, D v ∂μ)
  have hXm : Measurable X := (measurable_deformedShiftDeletionTrace i hz).sub_const _
  have hX : MemLp X 2 μ := (memLp_const (4/|z.im| : ℝ)).of_le hXm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_centered_deformedShiftDeletionTrace_le_rank (μ := μ) i hz w)
  have h := norm_integral_tilted_mul_le_sqrt_moments hW hX (M := 1) zero_le_one
    (W := fun _ => (1 : ℂ)) (fun _ => norm_one.le)
  simp only [one_mul] at h
  refine h.trans ?_
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hW₂)

/-- The cut-off strip only needs the inverse-height rank cap. A
square-normalized covariance inherits this cap at both signs. -/
theorem norm_deformedShiftComplexDeletionCovariance_le_rank_of_squareNormalized
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : MemLp W 2 μ)
    (hW₂ : (∫ w, ‖W w‖^2 ∂μ) ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤ 4/|z.im| := by
  let D := deformedShiftDeletionTrace i z
  let a := |z.im|
  have ha : 0 < a := abs_pos.mpr hz
  have hBound : (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤ (4/a)^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const ((4/a)^2)) (ae_of_all _ fun w =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_centered_deformedShiftDeletionTrace_le_rank (μ := μ) i hz w) 2)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  refine (norm_deformedShiftComplexDeletionCovariance_le_sqrt_of_squareNormalized i hW hW₂ hz).trans
    ((Real.sqrt_le_sqrt hBound).trans_eq ?_)
  exact Real.sqrt_sq (by positivity)

end LevyProbe
