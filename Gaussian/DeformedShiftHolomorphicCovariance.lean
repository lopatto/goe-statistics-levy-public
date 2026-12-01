module

public import Gaussian.ShiftWeightedHolomorphy
public import Gaussian.DeformedShiftCovarianceHolomorphic
public import Gaussian.DeformedShiftCavitySpectral
public import Gaussian.DiagonalResolventComplex

/-! The centered Schur trace and the diagonal resolvent covariances are
holomorphic under their actual integrable ensemble weights. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The normalized full trace is holomorphic for a fixed sample on both
spectral half-planes. -/
theorem differentiableAt_traceResolvent_complex {n : ℕ} (w : UpperEntries n)
    {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (fun q : ℂ => traceResolvent w q.re q.im) z := by
  have h (q : ℂ) : traceResolvent w q.re q.im = stieltjesVector (eigenvalue w) q := by
    simpa only [Complex.re_add_im] using traceResolvent_eq_stieltjesVector w q.re q.im
  rw [funext h]
  cases n with
  | zero =>
    suffices stieltjesVector (eigenvalue w) = fun _ => 0 by
      rw [this]
      exact differentiableAt_const _
    funext q
    simp [stieltjesVector]
  | succ n => exact (hasDerivAt_finiteStieltjes_of_ne (eigenvalue w) hz).differentiableAt

/-- Measurable sampling and holomorphy of the genuine unnormalized
full-minus-minor trace. -/
theorem differentiableAt_deformedShiftDeletionTrace {n : ℕ} (w : UpperEntries n)
    (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (fun q => deformedShiftDeletionTrace i q w) z := by
  simp only [deformedShiftDeletionTrace_eq_normalized]
  exact ((differentiableAt_traceResolvent_complex w hz).sub
    ((hasDerivAt_normalizedMinorResolventTrace_complex w i hz).differentiableAt)).const_mul _

/-- The actual deletion covariance is holomorphic even for the
unbounded integrable centered Schur weight of T2. -/
theorem differentiableOn_deformedShiftComplexDeletionCovariance_of_integrable_weight
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ) :
    DifferentiableOn ℂ (deformedShiftComplexDeletionCovariance μ i W) {z : ℂ | z.im ≠ 0} := by
  let F (z : ℂ) := deformedShiftDeletionTrace i z
  have hFm (z : ℂ) (hz : z.im ≠ 0) : Measurable (F z) := measurable_deformedShiftDeletionTrace i hz
  have hFd (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun q => F q w) z := differentiableAt_deformedShiftDeletionTrace w i hz
  have hFc (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      ‖F z w‖ ≤ 2/|z.im| := norm_deformedShiftDeletionTrace_le i hz w
  have hWD := differentiableOn_integral_mul_nonreal_of_integrable_weight hW hWI hFm hFd
    (show 0 ≤ (2:ℝ) by norm_num) hFc
  have h₁ := differentiableOn_integral_mul_nonreal_of_integrable_weight
    (μ := μ) (W := fun _ => (1 : ℂ)) measurable_const (integrable_const _) hFm hFd
    (show 0 ≤ (2:ℝ) by norm_num) hFc
  have hD : DifferentiableOn ℂ (fun z => ∫ w, F z w ∂μ) {z : ℂ | z.im ≠ 0} := by
    simpa only [one_mul] using h₁
  refine (hWD.sub (hD.const_mul (∫ w, W w ∂μ))).congr ?_
  intro z hz
  have hz' : z.im ≠ 0 := hz
  have hWF : Integrable (fun w => W w*F z w) μ :=
    hWI.mul_bdd (hFm z hz').aestronglyMeasurable (ae_of_all _ fun w => hFc w z hz')
  unfold deformedShiftComplexDeletionCovariance
  change (∫ w, W w*(F z w-(∫ v, F z v ∂μ)) ∂μ) = _
  simp_rw [mul_sub]
  rw [integral_sub hWF (hWI.mul_const _),integral_mul_const,Pi.sub_apply,mul_comm (∫ w, W w ∂μ)]

/-- The universal diagonal inverse-height bound is symmetric under
physical complex reflection. -/
theorem norm_diagonalResolventComplex_le_inv_abs_im {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖diagonalResolventComplex w i z‖ ≤ 1/|z.im| := by
  rcases lt_or_gt_of_ne hz with h | h
  · have h' : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hb := norm_diagonalResolventComplex_le_inv_of_im_pos w i h'
    simpa only [diagonalResolventComplex_conj,Complex.norm_conj,Complex.conj_im,abs_of_neg h,one_div] using hb
  · simpa only [abs_of_pos h,one_div] using norm_diagonalResolventComplex_le_inv_of_im_pos w i h

/-- The square-integrable phase is not required for this analytic step:
the sitewise resolvent covariance uses only integrability of the weight. -/
def shiftDiagonalResolventCovarianceComplex {n : ℕ} (μ : Measure (UpperEntries n))
    (i : Fin n) (W : UpperEntries n → ℂ) (z : ℂ) : ℂ :=
  ∫ w, W w*(diagonalResolventComplex w i z-(∫ v, diagonalResolventComplex v i z ∂μ)) ∂μ

theorem differentiableOn_shiftDiagonalResolventCovarianceComplex
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ) :
    DifferentiableOn ℂ (shiftDiagonalResolventCovarianceComplex μ i W) {z : ℂ | z.im ≠ 0} := by
  let F (z : ℂ) (w : UpperEntries n) := diagonalResolventComplex w i z
  have hFm (z : ℂ) (hz : z.im ≠ 0) : Measurable (F z) := measurable_diagonalResolventComplex i hz
  have hFd (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun q => F q w) z := differentiableAt_diagonalResolventComplex w i hz
  have hFc (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      ‖F z w‖ ≤ 1/|z.im| := norm_diagonalResolventComplex_le_inv_abs_im w i hz
  have hWD := differentiableOn_integral_mul_nonreal_of_integrable_weight hW hWI hFm hFd
    (show 0 ≤ (1:ℝ) by norm_num) hFc
  have h₁ := differentiableOn_integral_mul_nonreal_of_integrable_weight
    (μ := μ) (W := fun _ => (1 : ℂ)) measurable_const (integrable_const _) hFm hFd
    (show 0 ≤ (1:ℝ) by norm_num) hFc
  have hD : DifferentiableOn ℂ (fun z => ∫ w, F z w ∂μ) {z : ℂ | z.im ≠ 0} := by
    simpa only [one_mul] using h₁
  refine (hWD.sub (hD.const_mul (∫ w, W w ∂μ))).congr ?_
  intro z hz
  have hz' : z.im ≠ 0 := hz
  have hWF : Integrable (fun w => W w*F z w) μ :=
    hWI.mul_bdd (hFm z hz').aestronglyMeasurable (ae_of_all _ fun w => hFc w z hz')
  unfold shiftDiagonalResolventCovarianceComplex
  change (∫ w, W w*(F z w-(∫ v, F z v ∂μ)) ∂μ) = _
  simp_rw [mul_sub]
  rw [integral_sub hWF (hWI.mul_const _),integral_mul_const,Pi.sub_apply,mul_comm (∫ w, W w ∂μ)]

end LevyProbe
