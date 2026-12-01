module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The semicircle density in Hermite oscillator coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The semicircle with total mass n and turning point √(2n). -/
def oscillatorSemicircleDensity (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2*(n : ℝ)-x^2)/Real.pi

theorem oscillatorSemicircleDensity_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ oscillatorSemicircleDensity n x :=
  div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le

theorem oscillatorSemicircleDensity_neg (n : ℕ) (x : ℝ) :
    oscillatorSemicircleDensity n (-x) = oscillatorSemicircleDensity n x := by
  simp only [oscillatorSemicircleDensity,neg_sq]

theorem oscillatorSemicircleDensity_zero_of_sqrt_le_abs (n : ℕ) (x : ℝ)
    (h : Real.sqrt (2*(n : ℝ)) ≤ |x|) : oscillatorSemicircleDensity n x = 0 := by
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity),sq_abs] at hq
  unfold oscillatorSemicircleDensity
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hq),zero_div]

theorem continuous_oscillatorSemicircleDensity (n : ℕ) :
    Continuous (oscillatorSemicircleDensity n) := by
  unfold oscillatorSemicircleDensity
  fun_prop

theorem integrable_oscillatorSemicircleDensity (n : ℕ) :
    Integrable (oscillatorSemicircleDensity n) := by
  apply (continuous_oscillatorSemicircleDensity n).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_Icc (a := -Real.sqrt (2*(n : ℝ)))
    (b := Real.sqrt (2*(n : ℝ)))) (fun x hx => ?_)
  apply oscillatorSemicircleDensity_zero_of_sqrt_le_abs
  exact (lt_of_not_ge fun h => hx (abs_le.mp h)).le

/-- The semicircle in oscillator coordinates has the correct particle mass. -/
theorem integral_oscillatorSemicircleDensity (n : ℕ) (hn : 0 < n) :
    (∫ x, oscillatorSemicircleDensity n x) = (n : ℝ) := by
  let A := Real.sqrt (2*(n : ℝ))
  let g := fun x : ℝ => Real.sqrt (1-x^2)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hSq : A^2 = 2*(n : ℝ) := Real.sq_sqrt (by positivity)
  have hSupport : (∫ x, oscillatorSemicircleDensity n x) =
      ∫ x in Icc (-A) A, oscillatorSemicircleDensity n x := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Icc (-A) A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,
        oscillatorSemicircleDensity_zero_of_sqrt_le_abs n x
          (lt_of_not_ge fun h => hx (abs_le.mp h)).le]
  have hg (x : ℝ) : oscillatorSemicircleDensity n x = (A/Real.pi)*g (x/A) := by
    unfold oscillatorSemicircleDensity g
    have he : A^2*(1-(x/A)^2) = 2*(n : ℝ)-x^2 := by
      rw [mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hA.ne')]
      linarith only [hSq]
    rw [← he,Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA.le]
    ring
  rw [hSupport,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hA.le)]
  simp_rw [hg]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div g hA.ne']
  simp only [neg_div,div_self hA.ne',smul_eq_mul]
  rw [show (∫ x in (-1 : ℝ)..1, g x) = Real.pi/2 from integral_sqrt_one_sub_sq]
  field_simp [Real.pi_pos.ne']
  linarith only [hSq]

theorem integral_Iic_zero_oscillatorSemicircleDensity (n : ℕ) (hn : 0 < n) :
    (∫ x in Iic (0 : ℝ), oscillatorSemicircleDensity n x) = (n : ℝ)/2 := by
  have hSplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
    (integrable_oscillatorSemicircleDensity n)
  rw [compl_Iic,integral_oscillatorSemicircleDensity n hn] at hSplit
  have hReflect := integral_comp_neg_Iic 0 (oscillatorSemicircleDensity n)
  simp only [oscillatorSemicircleDensity_neg,neg_zero] at hReflect
  linarith only [hSplit,hReflect]

/-- The semicircle tail beyond a point in the positive bulk is bounded by
the width times the maximum density of the remaining support. -/
theorem integral_Ioi_oscillatorSemicircleDensity_le (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hxa : x ≤ Real.sqrt (2*(n : ℝ))) :
    (∫ y in Ioi x, oscillatorSemicircleDensity n y) ≤
      oscillatorSemicircleDensity n x*(Real.sqrt (2*(n : ℝ))-x) := by
  let A := Real.sqrt (2*(n : ℝ))
  have hEq : (∫ y in Ioi x, oscillatorSemicircleDensity n y) =
      ∫ y in Ioc x A, oscillatorSemicircleDensity n y := by
    have he : Ioi x ∩ Ioc x A = Ioc x A := inter_eq_right.mpr fun _ h => h.1
    rw [← he, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    by_cases h : y ≤ A
    · exact (indicator_of_mem (show y ∈ Ioc x A from ⟨hy,h⟩) _).symm
    · rw [indicator_of_notMem (show y ∉ Ioc x A from fun hh => h hh.2)]
      exact oscillatorSemicircleDensity_zero_of_sqrt_le_abs n y
        ((le_of_not_ge h).trans (le_abs_self y))
  rw [hEq,← intervalIntegral.integral_of_le hxa]
  calc
    _ ≤ ∫ _y in x..A, oscillatorSemicircleDensity n x := by
      apply intervalIntegral.integral_mono_on hxa
      · exact (continuous_oscillatorSemicircleDensity n).intervalIntegrable x A
      · exact continuous_const.intervalIntegrable x A
      · intro y hy
        unfold oscillatorSemicircleDensity
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
          (sub_le_sub_left (pow_le_pow_left₀ hx hy.1 2) _)) Real.pi_pos.le
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

end LevyProbe
