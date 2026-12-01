module

public import Gaussian.TruncatedCauchyLaw
public import Gaussian.TruncatedCauchyAnnulusMoment
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Exponential tails uniform as the small-jump cutoff is removed. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace LevyProbe

private theorem truncatedCauchyAnnulusLaw_measure_mul_gt_le (time density : ℝ≥0)
    {inner outer : ℝ} (hInner : 0 < inner) (hOrder : inner < outer)
    {q : ℝ} (hq : |q| * outer ≤ 1) (r : ℝ) :
    truncatedCauchyAnnulusLaw time density inner outer {z | r < q * z} ≤
      ENNReal.ofReal (Real.exp (2 * (time : ℝ) * (density : ℝ) * q^2 * outer - r)) := by
  let μ := truncatedCauchyAnnulusLaw time density inner outer
  let f (z : ℝ) := ENNReal.ofReal (Real.exp (q * z))
  let level := ENNReal.ofReal (Real.exp r)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hLevel : level ≠ 0 := by
    unfold level
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos r)
  have hBound := meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable hLevel ENNReal.ofReal_ne_top
  have hSubset : {z | r < q * z} ⊆ {z | level ≤ f z} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz.le)
  have hMoment := lintegral_exp_truncatedCauchyAnnulusLaw_le time density hInner hOrder hq
  calc
    _ ≤ μ {z | level ≤ f z} := measure_mono hSubset
    _ ≤ (∫⁻ z, f z ∂μ) / level := hBound
    _ ≤ ENNReal.ofReal (Real.exp (2 * (time : ℝ) * (density : ℝ) * q^2 * outer)) / level :=
      ENNReal.div_le_div_right hMoment _
    _ = _ := by
      dsimp [level]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos r), ← Real.exp_sub]

/-- `universalityperturbation2`: the cutoff law has an exponential
one-sided tail. The proof uses the same bound throughout the weak
approximation, with an open strict tail event. -/
theorem truncatedCauchyLaw_measure_mul_gt_le (time density : ℝ≥0)
    {cutoff : ℝ≥0} (hCutoff : 0 < cutoff) {q : ℝ} (hq : |q| * (cutoff : ℝ) ≤ 1) (r : ℝ) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ) {z | r < q * z} ≤
      ENNReal.ofReal (Real.exp (2 * (time : ℝ) * (density : ℝ) * q^2 * (cutoff : ℝ) - r)) := by
  have hη : 0 < (cutoff : ℝ) := by exact_mod_cast hCutoff
  let ε (n : ℕ) := (cutoff : ℝ) / ((n : ℝ) + 2)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεOrder (n : ℕ) : ε n < (cutoff : ℝ) := by
    dsimp [ε]
    exact div_lt_self hη (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hDenom : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hεLim : Tendsto ε atTop (𝓝 0) := hDenom.const_div_atTop _
  have hWeak := tendsto_truncatedCauchyAnnulusLaw time density cutoff hε hεOrder hεLim
  have hOpen : IsOpen {z : ℝ | r < q * z} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hLimit := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hOpen
  have hBounds : ∀ᶠ n in atTop, truncatedCauchyAnnulusLaw time density (ε n) cutoff {z | r < q * z} ≤
      ENNReal.ofReal (Real.exp (2 * (time : ℝ) * (density : ℝ) * q^2 * (cutoff : ℝ) - r)) :=
    Eventually.of_forall fun n =>
      truncatedCauchyAnnulusLaw_measure_mul_gt_le time density (hε n) (hεOrder n) hq r
  exact hLimit.trans (liminf_le_of_frequently_le hBounds.frequently)

/-- `universalityperturbation2`: exponential tails at the spatial cutoff
scale, sufficient for the polynomially separated region of LSY v4 (3.95). -/
theorem truncatedCauchyLaw_measure_abs_gt_le (time density : ℝ≥0)
    {cutoff : ℝ≥0} (hCutoff : 0 < cutoff) (r : ℝ) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ) {z | r < |z|} ≤
      2 * ENNReal.ofReal (Real.exp ((2 * (time : ℝ) * (density : ℝ) - r) / (cutoff : ℝ))) := by
  let η : ℝ := cutoff
  have hη : 0 < η := by exact_mod_cast hCutoff
  have hPos : |η⁻¹| * η ≤ 1 := by rw [abs_of_nonneg (inv_nonneg.mpr hη.le), inv_mul_cancel₀ hη.ne']
  have hNeg : |-η⁻¹| * η ≤ 1 := by rwa [abs_neg]
  have hR := truncatedCauchyLaw_measure_mul_gt_le time density hCutoff hPos (r / η)
  have hL := truncatedCauchyLaw_measure_mul_gt_le time density hCutoff hNeg (r / η)
  have hScale : 2 * (time : ℝ) * (density : ℝ) * (η⁻¹)^2 * η - r / η =
      (2 * (time : ℝ) * (density : ℝ) - r) / η := by
    field_simp [hη.ne']
  rw [neg_sq, hScale] at hL
  rw [hScale] at hR
  have hSet : {z : ℝ | r < |z|} = {z : ℝ | r / η < η⁻¹ * z} ∪ {z : ℝ | r / η < -η⁻¹ * z} := by
    ext z
    simp only [mem_ofPred_eq, Set.mem_union, lt_abs, ← div_eq_inv_mul, neg_mul]
    rw [← neg_div, div_lt_div_iff_of_pos_right hη, div_lt_div_iff_of_pos_right hη]
  rw [hSet]
  exact (measure_union_le _ _).trans (by
    rw [two_mul]
    exact add_le_add hR hL)

end LevyProbe
