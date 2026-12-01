module

public import Gaussian.DeformedShiftDenominatorVariance
public import Gaussian.DeformedShiftDenominatorRowMoments
public import Gaussian.DeformedShiftNativeDensity
public import Gaussian.DeformedShiftTraceReflection
import Gaussian.GOEConditioning

/-! Above the bulk strip, the pathwise and ensemble denominators need
only their inverse-height floors, and the row uses the spectral cap. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- The true averaged Schur denominator retains the same signed imaginary
height as the pathwise denominator, even without a bulk density lower bound. -/
theorem abs_height_le_norm_integral_deformedShiftSchurDenominator
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z.im ≠ 0) :
    |z.im| ≤ ‖∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u s‖ := by
  let μ := gaussianFrom u s
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hm : Integrable m μ := (integrable_const |z.im|⁻¹).mono'
    (measurable_normalizedMinorResolventTrace i z.re hz).aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hMean := integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i hs hz
  rw [hMean]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,
    Complex.ofReal_re,zero_mul,add_zero]
  have hM : (∫ w, m w ∂μ).im = ∫ w, (m w).im ∂μ := (integral_im hm).symm
  rw [hM]
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hnonpos (w : UpperEntries n) : (m w).im ≤ 0 := by
      have hNonneg := im_normalizedMinorResolventTrace_nonneg w i z.re (-z.im) (neg_pos.mpr hneg)
      have hR := normalizedMinorResolventTrace_reflect_height w i z.re (neg_ne_zero.mpr hz)
      rw [neg_neg] at hR
      change (normalizedMinorResolventTrace w i z.re z.im).im ≤ 0
      rw [hR,Complex.conj_im]
      exact neg_nonpos.mpr hNonneg
    have hI : (∫ w, (m w).im ∂μ) ≤ 0 := integral_nonpos hnonpos
    rw [abs_of_neg hneg,abs_of_nonpos (add_nonpos hneg.le (mul_nonpos_of_nonneg_of_nonpos hs hI))]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hs hI]
  · have hI : 0 ≤ ∫ w, (m w).im ∂μ :=
      integral_nonneg fun w => im_normalizedMinorResolventTrace_nonneg w i z.re z.im hpos
    rw [abs_of_pos hpos,abs_of_nonneg (add_nonneg hpos.le (mul_nonneg hs hI))]
    exact le_add_of_nonneg_right (mul_nonneg hs hI)

/-- At arbitrary nonreal height the actual centered row has the coarse
inverse-height Gaussian variance, without a local-law event. -/
theorem integral_norm_sq_gaussianSchurFluctuation_le_of_height
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z.im ≠ 0) :
    let μ := gaussianFrom u s
    let a := |z.im|
    (∫ w, ‖gaussianSchurFluctuation w s i ∅ z.re z.im‖^2 ∂μ) ≤
      (8*Real.exp 1*(200000:ℝ)^2)*s^2/((n : ℝ)*a^2) := by
  intro μ a
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have ha : 0 < a := abs_pos.mpr hz
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFree : |(deformedFreeStieltjesComplex u s z).im| ≤ a⁻¹ :=
    (Complex.abs_im_le_norm _).trans (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u hs hz)
  have hC := (integral_norm_pow_gaussianSchurFluctuation_le_of_nativeMinor u hu i hs hz
    (k := 2) (by decide) (M := a⁻¹) (K := 0) (inv_nonneg.mpr ha.le) le_rfl
    (G := ∅) MeasurableSet.empty hFree (by simp)).2
  dsimp only at hC
  rw [compl_empty,probReal_univ,mul_one,zero_div,add_zero,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hC
  refine hC.trans_eq ?_
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,mul_one]
  change 2*Real.exp 1*2*(200000*(s/(n : ℝ)))^2*((n : ℝ)*a⁻¹/a+(n : ℝ)/a^2) =
    8*Real.exp 1*(40000000000:ℝ)*s^2/((n : ℝ)*a^2)
  field_simp [hN.ne',ha.ne']
  ring

end LevyProbe
