module

public import Gaussian.TruncatedCauchyProfile
public import Gaussian.TruncatedCauchyExponentialTail
import Gaussian.ProbabilityCharFunDensityConv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pointwise exponential tails of the cutoff transition density. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyProbe

private theorem truncatedCauchyLebesgueDensity_sup {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hη : 0 < cutoff) (x : ℝ) :
    truncatedCauchyLebesgueDensity time density cutoff x ≤
      Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) *
        (Real.pi⁻¹ * (Real.pi * (density : ℝ) * (time : ℝ))⁻¹) := by
  have hPos : 0 < Real.pi * (density : ℝ) * (time : ℝ) := by positivity
  refine (truncatedCauchyLebesgueDensity_le_cauchyPDF ht hρ hη x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [cauchyPDFReal_def, sub_zero, Real.coe_toNNReal _ hPos.le]
  calc
    _ ≤ Real.pi⁻¹ * (Real.pi * (density : ℝ) * (time : ℝ)) *
        ((Real.pi * (density : ℝ) * (time : ℝ))^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      exact le_add_of_nonneg_left (sq_nonneg x)
    _ = _ := by field_simp [Real.pi_pos.ne', hPos.ne']

/-- `universalityperturbation2`: convolution at the midpoint transfers the
cutoff-scale exponential probability bound to the pointwise heat kernel.
This quantifies the far region in LSY v4 (3.95). -/
theorem truncatedCauchyLebesgueDensity_exp_tail {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {x : ℝ} (hx : x ≠ 0) :
    let half : ℝ≥0 := time / 2
    let M : ℝ := Real.exp (2 * (half : ℝ) * (density : ℝ) / (cutoff : ℝ)) *
      (Real.pi⁻¹ * (Real.pi * (density : ℝ) * (half : ℝ))⁻¹)
    truncatedCauchyLebesgueDensity time density cutoff x ≤
      4 * M * Real.exp ((2 * (half : ℝ) * (density : ℝ) - |x| / 3) / (cutoff : ℝ)) := by
  let half : ℝ≥0 := time / 2
  let M : ℝ := Real.exp (2 * (half : ℝ) * (density : ℝ) / (cutoff : ℝ)) *
    (Real.pi⁻¹ * (Real.pi * (density : ℝ) * (half : ℝ))⁻¹)
  have hHalf : 0 < half := div_pos hTime (by norm_num)
  have hSum : half + half = time := by
    apply NNReal.coe_injective
    simp only [half, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let μ : Measure ℝ := truncatedCauchyLaw half density cutoff
  let p := truncatedCauchyLebesgueDensity half density cutoff
  have hp : Continuous p := (contDiff_truncatedCauchyLebesgueDensity hHalf hDensity hCutoff).continuous
  have hpInt : Integrable p := (truncatedCauchyLebesgueDensity_mass hHalf hDensity hCutoff).1
  obtain ⟨hpNonneg, hMeasure⟩ := truncatedCauchyLebesgueDensity_spec hHalf hDensity hCutoff
  have hBound (z : ℝ) : p z ≤ M := truncatedCauchyLebesgueDensity_sup hHalf hDensity hCutoff z
  have hConv : truncatedCauchyLebesgueDensity time density cutoff x = ∫ z, p (x - z) ∂μ := by
    change probabilityCharFunDensity (truncatedCauchyLaw time density cutoff) x = _
    rw [← hSum, ← truncatedCauchyLaw_conv]
    exact probabilityCharFunDensity_conv
      (integrable_charFun_truncatedCauchyLaw hHalf hDensity hCutoff) x
  have hMeas : Measurable (fun z => ENNReal.ofReal (p z)) :=
    ENNReal.measurable_ofReal.comp hp.measurable
  change μ = volume.withDensity (fun z => ENNReal.ofReal (p z)) at hMeasure
  rw [hMeasure, integral_withDensity_eq_integral_toReal_smul hMeas (by simp)] at hConv
  have hConvert (z : ℝ) : (ENNReal.ofReal (p z)).toReal • p (x - z) = p z * p (x - z) := by
    rw [ENNReal.toReal_ofReal (hpNonneg z), smul_eq_mul]
  simp_rw [hConvert] at hConv
  have hIntegrable : Integrable (fun z => p z * p (x - z)) := by
    apply (hpInt.const_mul M).mono' (by fun_prop)
    filter_upwards with z
    have hN (y : ℝ) : 0 ≤ p y := hpNonneg y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hN z) (hN (x - z))), mul_comm (p z)]
    exact mul_le_mul_of_nonneg_right (hBound _) (hN z)
  let R : ℝ := |x| / 3
  let A : Set ℝ := {z | R < |z|}
  let tail := A.indicator p
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hTailInt : Integrable tail := (integrable_indicator_iff hA).mpr hpInt.integrableOn
  have hTailAffine : Integrable (fun z => tail (x - z)) :=
    volume.measurePreserving_sub_left x |>.integrable_comp_of_integrable hTailInt
  have hShift : (∫ z, tail (x - z)) = ∫ z, tail z :=
    integral_sub_left_eq_self tail volume x
  have hTailNonneg (z : ℝ) : 0 ≤ tail z := Set.indicator_nonneg (fun z _ => hpNonneg z) z
  have hSeparated (z : ℝ) : z ∈ A ∨ x - z ∈ A := by
    by_contra! hViolation
    have hDist := abs_add_le z (x - z)
    rw [show z + (x - z) = x by ring] at hDist
    change ¬R < |z| ∧ ¬R < |x - z| at hViolation
    have hx' : 0 < |x| := abs_pos.2 hx
    dsimp [R] at hViolation
    linarith only [hDist, not_lt.mp hViolation.1, not_lt.mp hViolation.2, hx']
  have hPointwise (z : ℝ) : p z * p (x - z) ≤ M * (tail z + tail (x - z)) := by
    rcases hSeparated z with hz | hz
    · rw [show tail z = p z from Set.indicator_of_mem hz _]
      calc
        _ ≤ p z * M := mul_le_mul_of_nonneg_left (hBound _) (hpNonneg z)
        _ = M * p z := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hTailNonneg _)) hM
    · rw [show tail (x - z) = p (x - z) from Set.indicator_of_mem hz _]
      exact (mul_le_mul_of_nonneg_right (hBound z) (hpNonneg (x - z))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hTailNonneg _)) hM)
  have hTailBound : (∫ z, tail z) ≤
      2 * Real.exp ((2 * (half : ℝ) * (density : ℝ) - R) / (cutoff : ℝ)) := by
    have h := truncatedCauchyLaw_measure_abs_gt_le half density hCutoff R
    change μ A ≤ _ at h
    have hSetInt : Integrable p (volume.restrict A) := hpInt.integrableOn
    rw [hMeasure, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hSetInt
      (Eventually.of_forall hpNonneg), show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [show (∫ z, tail z) = ∫ z in A, p z from integral_indicator hA]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  change truncatedCauchyLebesgueDensity time density cutoff x ≤
    4 * M * Real.exp ((2 * (half : ℝ) * (density : ℝ) - R) / (cutoff : ℝ))
  rw [hConv]
  calc
    _ ≤ ∫ z, M * (tail z + tail (x - z)) :=
      integral_mono hIntegrable ((hTailInt.add hTailAffine).const_mul M) hPointwise
    _ = M * ((∫ z, tail z) + ∫ z, tail z) := by
      rw [integral_const_mul, integral_add hTailInt hTailAffine, hShift]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hTailBound hTailBound) hM
      nlinarith only [h]

end LevyProbe
