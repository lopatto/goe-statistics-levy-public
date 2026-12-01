module

public import Gaussian.DeformedShiftCovarianceHolomorphic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The rank cap and actual squared deletion moment control the holomorphic weighted kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

private theorem memLp_deformedShiftDeletionTrace {n : ℕ} {μ : Measure (UpperEntries n)}
    [IsProbabilityMeasure μ] (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (deformedShiftDeletionTrace i z) 2 μ :=
  (memLp_const (2/|z.im| : ℝ)).of_le (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_deformedShiftDeletionTrace_le i hz w)

private theorem integral_norm_le_sqrt_integral_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    (∫ w, ‖X w‖ ∂μ) ≤ Real.sqrt (∫ w, ‖X w‖^2 ∂μ) := by
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq hConj
    (show MemLp X (ENNReal.ofReal (2 : ℝ)) μ by simpa using hX)
    (show MemLp (fun _ : Ω => (1 : ℂ)) (ENNReal.ofReal (2 : ℝ)) μ from memLp_const _)
  simpa only [norm_one,one_pow,mul_one,Real.one_rpow,integral_const,probReal_univ,one_smul,
    one_div,Real.sqrt_eq_rpow,Real.rpow_two] using h

/-- The global rank bound controls the covariance on the entire nonreal
plane, including the region where the native local law is not used. -/
theorem norm_deformedShiftComplexDeletionCovariance_le_rank
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤ 4*M/|z.im| := by
  let D := deformedShiftDeletionTrace i z
  let m := ∫ w, D w ∂μ
  have hm : ‖m‖ ≤ 2/|z.im| := by
    refine (norm_integral_le_of_norm_le (integrable_const (2/|z.im|)) (ae_of_all _ ?_)).trans_eq ?_
    · exact norm_deformedShiftDeletionTrace_le i hz
    · rw [integral_const,probReal_univ,one_smul]
  have hP (w : UpperEntries n) : ‖D w-m‖ ≤ 4/|z.im| := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_deformedShiftDeletionTrace_le i hz w) hm).trans_eq ?_)
    ring
  unfold deformedShiftComplexDeletionCovariance
  refine (norm_integral_le_of_norm_le (integrable_const (4*M/|z.im|)) (ae_of_all _ fun w => ?_)).trans_eq ?_
  · change ‖W w*(D w-m)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hWM w) (hP w) (norm_nonneg _) hM).trans_eq (by ring)
  · rw [integral_const,probReal_univ,one_smul]

/-- Cauchy–Schwarz turns the actual centered deletion second moment into
a uniform covariance envelope against every bounded weight. -/
theorem norm_deformedShiftComplexDeletionCovariance_le_sqrt
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    {z : ℂ} (hz : z.im ≠ 0) :
    let D := deformedShiftDeletionTrace i z
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤ M*
      Real.sqrt (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) := by
  intro D
  let X (w : UpperEntries n) := D w-(∫ v, D v ∂μ)
  have hX : MemLp X 2 μ := (memLp_deformedShiftDeletionTrace (μ := μ) i hz).sub (memLp_const _)
  have hI : Integrable (fun w => M*‖X w‖) μ := (hX.integrable (by norm_num)).norm.const_mul _
  change ‖∫ w, W w*X w ∂μ‖ ≤ _
  refine (norm_integral_le_of_norm_le hI (ae_of_all _ fun w => ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hWM w) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_integral_norm_sq hX) hM

end LevyProbe
