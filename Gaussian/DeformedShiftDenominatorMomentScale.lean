module

public import Gaussian.DeformedShiftSchurHigherIntegrability
public import Gaussian.DeformedShiftDenominatorMean
import Gaussian.GOEConditioning

/-! The high absolute moments of the centered denominator reduce to
the three real Gaussian Schur inputs used in the reciprocal remainder. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LevyProbe

private theorem pow_sum_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (k : ℕ) :
    (x+y+z)^k ≤ (3:ℝ)^k*(x^k+y^k+z^k) := by
  let m := max x (max y z)
  have hxm : x ≤ m := le_max_left _ _
  have hym : y ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hzm : z ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hM : m^k ≤ x^k+y^k+z^k := by
    dsimp only [m]
    rcases le_total x (max y z) with h | h
    · rw [max_eq_right h]
      rcases le_total y z with hyz | hzy
      · rw [max_eq_right hyz]
        linarith only [pow_nonneg hx k,pow_nonneg hy k]
      · rw [max_eq_left hzy]
        linarith only [pow_nonneg hx k,pow_nonneg hz k]
    · rw [max_eq_left h]
      linarith only [pow_nonneg hy k,pow_nonneg hz k]
  calc
    _ ≤ (3*m)^k := pow_le_pow_left₀ (by positivity) (by linarith only [hxm,hym,hzm]) _
    _ = (3:ℝ)^k*m^k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

/-- At every nonreal height the absolute centered denominator moment is
controlled by the minor, the true Gaussian diagonal, and the row moment. -/
theorem integral_norm_pow_centered_deformedShiftSchurDenominator_le_of_moments
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let d (w : UpperEntries n) := gaussianDiagonalIncrement u w i
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    (∫ w, ‖A w-(∫ v, A v ∂μ)‖^k ∂μ) ≤ (3:ℝ)^k*
      (t^k*(∫ w, ‖m w-(∫ v, m v ∂μ)‖^k ∂μ)+(∫ w, |d w|^k ∂μ)+(∫ w, ‖Q w‖^k ∂μ)) := by
  intro μ A m d Q
  let X (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hm : MemLp m k μ := (memLp_const (|z.im|⁻¹ : ℝ)).of_le
    (measurable_normalizedMinorResolventTrace i z.re hz).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hX : MemLp X k μ := hm.sub (memLp_const _)
  have hd : MemLp d k μ :=
    (memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by simp)).sub
      (memLp_const (symmetricFill u i i))
  have hQ : MemLp Q k μ := memLp_gaussianSchurFluctuation_empty_nat_of_ne u hu i ht hz hk
  have hXi := hX.integrable_norm_pow'.const_mul (t^k)
  have hdi : Integrable (fun w => |d w|^k) μ := by
    simpa only [Real.norm_eq_abs] using hd.integrable_norm_pow'
  have hQi := hQ.integrable_norm_pow'
  have hA (w : UpperEntries n) : A w-(∫ v, A v ∂μ) = (t : ℂ)*X w-(d w : ℂ)+Q w := by
    change deformedShiftSchurDenominator w i z.re z.im -
      (∫ v, deformedShiftSchurDenominator v i z.re z.im ∂gaussianFrom u t) = _
    rw [integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hz,
      deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz,Complex.re_add_im]
    unfold X m d Q μ
    ring
  have hPt (w : UpperEntries n) :
      ‖A w-(∫ v, A v ∂μ)‖^k ≤ (3:ℝ)^k*(t^k*‖X w‖^k+|d w|^k+‖Q w‖^k) := by
    rw [hA]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) _).trans ?_
    rw [norm_mul,Complex.norm_of_nonneg ht,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_pow] using pow_sum_three_le (mul_nonneg ht (norm_nonneg (X w)))
      (abs_nonneg (d w)) (norm_nonneg (Q w)) k
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)
    (((hXi.add hdi).add hQi).const_mul _) (ae_of_all _ hPt)).trans_eq ?_
  rw [integral_const_mul,integral_add' (hXi.add hdi) hQi,integral_add' hXi hdi,integral_const_mul]

end LevyProbe
