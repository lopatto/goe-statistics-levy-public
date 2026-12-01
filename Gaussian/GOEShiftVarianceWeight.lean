module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The semicircle weight in the GOE variance of BEYY v3, Theorem 5.4. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace LevyProbe

/-- The one-variable endpoint factor in the GOE variance weight. -/
def goeShiftVarianceEndpoint (x : ℝ) : ℝ := (Real.sqrt (4 - x^2))⁻¹

/-- The two-variable weight in the GOE variance of BEYY v3, before the overall factor. -/
def goeShiftVarianceWeight (x y : ℝ) : ℝ :=
  (4 - x * y) / (Real.sqrt (4 - x^2) * Real.sqrt (4 - y^2))

theorem measurable_goeShiftVarianceEndpoint : Measurable goeShiftVarianceEndpoint := by
  unfold goeShiftVarianceEndpoint
  fun_prop

theorem measurable_goeShiftVarianceWeight : Measurable (Function.uncurry goeShiftVarianceWeight) := by
  unfold Function.uncurry goeShiftVarianceWeight
  fun_prop

theorem goeShiftVarianceEndpoint_nonneg (x : ℝ) : 0 ≤ goeShiftVarianceEndpoint x := by
  unfold goeShiftVarianceEndpoint
  positivity

/-- The arcsine endpoint factor is Lebesgue integrable on the open spectral interval. -/
theorem integrableOn_goeShiftVarianceEndpoint :
    IntegrableOn goeShiftVarianceEndpoint (Ioo (-2) 2) := by
  let r : ℝ := -(1 / 2)
  have hBase : IntegrableOn (fun u : ℝ => u ^ r) (Ioo 0 4) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0 : ℝ) < 4 by norm_num)).2 (by norm_num [r])
  have hPos : IntegrableOn (fun x : ℝ => (2 + x) ^ r) (Ioo (-2) 2) := by
    have h := ((measurePreserving_add_left (volume : Measure ℝ) 2).integrableOn_comp_preimage
      (Homeomorph.addLeft (2 : ℝ)).isClosedEmbedding.measurableEmbedding).2 hBase
    have hs : (fun x : ℝ => 2 + x) ⁻¹' Ioo 0 4 = Ioo (-2) 2 := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hs] at h
    exact h
  have hNeg : IntegrableOn (fun x : ℝ => (2 - x) ^ r) (Ioo (-2) 2) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).2 hPos
    have hs : (fun x : ℝ => -x) ⁻¹' Ioo (-2) 2 = Ioo (-2) 2 := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [hs] at h
    simpa only [Function.comp_def, sub_eq_add_neg] using h
  refine (hPos.add hNeg).mono' measurable_goeShiftVarianceEndpoint.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hLeft : 0 < 2 + x := by linarith [hx.1]
  have hRight : 0 < 2 - x := by linarith [hx.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (goeShiftVarianceEndpoint_nonneg _)]
  unfold goeShiftVarianceEndpoint
  by_cases hsign : 0 ≤ x
  · have hsq : 2 - x ≤ 4 - x ^ 2 := by nlinarith only [mul_nonneg hsign hRight.le, hRight.le]
    calc
      _ ≤ (Real.sqrt (2 - x))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hRight) (Real.sqrt_le_sqrt hsq)
      _ = (2 - x) ^ r := by
        dsimp only [r]
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hRight.le]
      _ ≤ (2 + x) ^ r + (2 - x) ^ r := le_add_of_nonneg_left (Real.rpow_nonneg hLeft.le _)
  · have hsq : 2 + x ≤ 4 - x ^ 2 := by
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hsign)) hLeft.le, hLeft.le]
    calc
      _ ≤ (Real.sqrt (2 + x))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hLeft) (Real.sqrt_le_sqrt hsq)
      _ = (2 + x) ^ r := by
        dsimp only [r]
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hLeft.le]
      _ ≤ (2 + x) ^ r + (2 - x) ^ r := le_add_of_nonneg_right (Real.rpow_nonneg hRight.le _)

private theorem sq_lt_four_of_mem_goeBulk {x : ℝ} (hx : x ∈ Ioo (-2) 2) : x ^ 2 < 4 := by
  have hA : |x| < (2 : ℝ) := abs_lt.mpr hx
  have hSq := pow_lt_pow_left₀ hA (abs_nonneg x) (by norm_num : 2 ≠ 0)
  simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using hSq

private theorem abs_mul_le_four_of_mem_goeBulk {x y : ℝ} (hx : x ∈ Ioo (-2) 2)
    (hy : y ∈ Ioo (-2) 2) : |x * y| ≤ 4 := by
  rw [abs_mul]
  have h := mul_le_mul (abs_lt.mpr hx).le (abs_lt.mpr hy).le (abs_nonneg y) zero_le_two
  norm_num at h
  exact h

/-- The BEYY weight dominates the unweighted difference-quotient energy throughout the bulk. -/
theorem one_le_goeShiftVarianceWeight {x y : ℝ} (hx : x ∈ Ioo (-2) 2) (hy : y ∈ Ioo (-2) 2) :
    1 ≤ goeShiftVarianceWeight x y := by
  have hX : 0 < 4 - x^2 := sub_pos.mpr (sq_lt_four_of_mem_goeBulk hx)
  have hY : 0 < 4 - y^2 := sub_pos.mpr (sq_lt_four_of_mem_goeBulk hy)
  have hXY : x * y ≤ 4 := (le_abs_self _).trans (abs_mul_le_four_of_mem_goeBulk hx hy)
  have hDen : 0 < Real.sqrt (4 - x^2) * Real.sqrt (4 - y^2) :=
    mul_pos (Real.sqrt_pos.mpr hX) (Real.sqrt_pos.mpr hY)
  have hSq : (4 - x^2) * (4 - y^2) ≤ (4 - x * y)^2 := by nlinarith only [sq_nonneg (x - y)]
  unfold goeShiftVarianceWeight
  rw [le_div_iff₀ hDen, one_mul, ← Real.sqrt_mul hX.le, ← Real.sqrt_sq (sub_nonneg.mpr hXY)]
  exact Real.sqrt_le_sqrt hSq

/-- The apparent edge singularity separates into two integrable one-variable factors. -/
theorem goeShiftVarianceWeight_le_endpoint {x y : ℝ} (hx : x ∈ Ioo (-2) 2)
    (hy : y ∈ Ioo (-2) 2) :
    goeShiftVarianceWeight x y ≤ 8 * goeShiftVarianceEndpoint x * goeShiftVarianceEndpoint y := by
  have hXY : 4 - x * y ≤ 8 := by linarith only [(abs_le.mp (abs_mul_le_four_of_mem_goeBulk hx hy)).1]
  unfold goeShiftVarianceWeight goeShiftVarianceEndpoint
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ ≤ 8 * ((Real.sqrt (4 - y ^ 2))⁻¹ * (Real.sqrt (4 - x ^ 2))⁻¹) :=
      mul_le_mul_of_nonneg_right hXY (by positivity)
    _ = _ := by ring

/-- The variance weight has a uniform bounded-bulk estimate on the central unit square. -/
theorem goeShiftVarianceWeight_le_two {x y : ℝ} (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) :
    goeShiftVarianceWeight x y ≤ 2 := by
  have hX := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hY := pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
  rw [sq_abs, one_pow] at hX hY
  have hSX := Real.sqrt_le_sqrt (show 3 ≤ 4 - x ^ 2 by linarith)
  have hSY := Real.sqrt_le_sqrt (show 3 ≤ 4 - y ^ 2 by linarith)
  have hD : 3 ≤ Real.sqrt (4 - x ^ 2) * Real.sqrt (4 - y ^ 2) := by
    have h := mul_le_mul hSX hSY (Real.sqrt_nonneg 3) (Real.sqrt_nonneg _)
    rwa [← pow_two, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))] at h
  have hDP : 0 < Real.sqrt (4 - x ^ 2) * Real.sqrt (4 - y ^ 2) := lt_of_lt_of_le (by norm_num) hD
  have hA : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr hx) (abs_nonneg _) (abs_le.mpr hy)
  unfold goeShiftVarianceWeight
  rw [div_le_iff₀ hDP]
  linarith only [(abs_le.mp hA).1, hD]

end LevyProbe
