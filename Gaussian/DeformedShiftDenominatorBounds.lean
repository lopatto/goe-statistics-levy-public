module

public import Gaussian.DeformedShiftDenominatorConditioning
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrability and upper-half-plane stability of the actual Schur denominator. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

theorem measurable_normalizedMinorResolventTrace {n : ℕ} (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    Measurable (fun w : UpperEntries n => normalizedMinorResolventTrace w i E η) := by
  unfold normalizedMinorResolventTrace Matrix.trace Matrix.diag
  exact (Finset.measurable_fun_sum _ fun j _ => measurable_minorResolvent_apply i j j E hη).div_const _

/-- The exact denominator has a square-integrable Gaussian realization. -/
theorem memLp_deformedShiftSchurDenominator {n : ℕ} (u : UpperEntries n)
    (i : Fin n) (t E : ℝ) {η : ℝ} (hη : 0 < η) :
    MemLp (fun w => deformedShiftSchurDenominator w i E η) 2 (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let V := (E : ℂ)+(η : ℂ)*Complex.I-(symmetricFill u i i : ℂ)
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
  have hm : MemLp m 2 μ := (memLp_const (η⁻¹ : ℝ)).of_le
    (measurable_normalizedMinorResolventTrace i E hη.ne').aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
      exact norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  have hd : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ : MemLp Q 2 μ := memLp_gaussianSchurFluctuation u t i ∅ E η hη
  have he (w : UpperEntries n) : deformedShiftSchurDenominator w i E η = V+(t : ℂ)*m w-d w+Q w :=
    deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t E hη.ne'
  simp_rw [he]
  exact (((memLp_const V).add (hm.const_mul _)).sub hd).add hQ

/-- The imaginary part of the exact Schur denominator dominates the
spectral height. This is the diagonal summand of Ward's identity. -/
theorem le_im_deformedShiftSchurDenominator {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    η ≤ (deformedShiftSchurDenominator w i E η).im := by
  let G := diagonalResolvent w i E η
  have hGim : 0 < G.im := diagonalResolvent_im_pos w i E η hη
  have hGnorm : 0 < ‖G‖ := hGim.trans_le (Complex.im_le_norm G)
  have hDiag : ‖G‖^2 ≤ G.im/η := by
    rw [← resolventEntry_ward w i E η hη.ne']
    exact Finset.single_le_sum (f := fun j => ‖resolventEntry w i j E η‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hMul : η*‖G‖^2 ≤ G.im := by
    rw [mul_comm]
    exact (le_div_iff₀ hη).1 hDiag
  change η ≤ (-G⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, ← Complex.sq_norm]
  exact (le_div_iff₀ (sq_pos_of_pos hGnorm)).2 hMul

/-- The positive-height lower bound survives the ensemble expectation. -/
theorem le_im_integral_deformedShiftSchurDenominator {n : ℕ} (u : UpperEntries n)
    (i : Fin n) (t E : ℝ) {η : ℝ} (hη : 0 < η) :
    η ≤ (∫ w, deformedShiftSchurDenominator w i E η ∂gaussianFrom u t).im := by
  let _ : IsProbabilityMeasure (gaussianFrom u t) := by
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hI := (memLp_deformedShiftSchurDenominator u i t E hη).integrable (by norm_num)
  change η ≤ RCLike.im (∫ w, deformedShiftSchurDenominator w i E η ∂gaussianFrom u t)
  rw [← integral_im hI]
  have h := integral_mono_ae (integrable_const η) hI.im
    (ae_of_all _ fun w => le_im_deformedShiftSchurDenominator w i E hη)
  simpa only [integral_const, probReal_univ, one_smul] using h

end LevyProbe
