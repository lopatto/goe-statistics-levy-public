module

public import Gaussian.GOEKernelScale
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The sign-kernel primitive used in the finite skew-moment calculation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace LevyProbe

/-- `universalityperturbation3`: the GOE sign kernel is antisymmetric. -/
theorem goeKernelSign_swap (x y : ℝ) : goeKernelSign y x = -goeKernelSign x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [goeKernelSign, h, not_lt_of_gt h]
  · simp [goeKernelSign]
  · simp [goeKernelSign, h, not_lt_of_gt h]

/-- `universalityperturbation3`: the sign primitive is the antiderivative of an integrable test. -/
def goeSignPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t, goeKernelSign x t * f t

/-- `universalityperturbation3`: split the sign primitive into a half-line integral and a constant. -/
theorem goeSignPrimitive_eq_integral_Iic {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    goeSignPrimitive f x = (∫ t in Iic x, f t) - (1 / 2) * ∫ t, f t := by
  unfold goeSignPrimitive
  have heq : ∀ᵐ t : ℝ ∂volume, goeKernelSign x t * f t = (Iic x).indicator f t - (1 / 2) * f t := by
    filter_upwards [(volume : Measure ℝ).ae_ne x] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [goeKernelSign, h, le_of_lt h]
      ring
    · simp [goeKernelSign, h, not_lt_of_gt h, not_le_of_gt h]
  rw [integral_congr_ae heq, integral_sub (hf.indicator measurableSet_Iic) (hf.const_mul _),
    integral_indicator measurableSet_Iic, integral_const_mul]

/-- `universalityperturbation3`: differences of the sign primitive are ordinary interval integrals. -/
theorem goeSignPrimitive_sub_eq_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f) (x y : ℝ) :
    goeSignPrimitive f x - goeSignPrimitive f y = ∫ t in y..x, f t := by
  rw [goeSignPrimitive_eq_integral_Iic hf, goeSignPrimitive_eq_integral_Iic hf,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

/-- `universalityperturbation3`: the sign primitive differentiates back to its continuous input. -/
theorem hasDerivAt_goeSignPrimitive {f : ℝ → ℝ} (hf : Integrable f) (hfc : Continuous f) (x : ℝ) :
    HasDerivAt (goeSignPrimitive f) (f x) x := by
  have hprim := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
    hf.intervalIntegrable hfc.stronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  apply (hprim.const_add (goeSignPrimitive f 0)).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by
    change goeSignPrimitive f y = goeSignPrimitive f 0 + ∫ t in 0..y, f t
    rw [← goeSignPrimitive_sub_eq_intervalIntegral hf y 0]
    ring

/-- `universalityperturbation3`: the sign primitive of an integrable even test vanishes at zero. -/
theorem goeSignPrimitive_zero_of_even {f : ℝ → ℝ} (hf : Integrable f)
    (hEven : ∀ t, f (-t) = f t) : goeSignPrimitive f 0 = 0 := by
  have hsym : (∫ t in Iic (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f t := by
    simpa only [hEven, neg_zero] using integral_comp_neg_Iic 0 f
  have hsplit := integral_add_compl (μ := volume) (s := Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic] at hsplit
  rw [goeSignPrimitive_eq_integral_Iic hf, ← hsplit, ← hsym]
  ring

/-- `universalityperturbation3`: the sign primitive inverts differentiation of a decaying integrand. -/
theorem goeSignPrimitive_deriv_eq {f f' : ℝ → ℝ} (hDeriv : ∀ x, HasDerivAt f (f' x) x)
    (hInt : Integrable f') (hTop : Tendsto f atTop (𝓝 0)) (hBot : Tendsto f atBot (𝓝 0))
    (x : ℝ) : goeSignPrimitive f' x = f x := by
  rw [goeSignPrimitive_eq_integral_Iic hInt,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hDeriv t) hInt.integrableOn hBot,
    integral_of_hasDerivAt_of_tendsto hDeriv hInt hBot hTop]
  ring

/-- `universalityperturbation3`: the sign primitive is bounded by half the L1 norm. -/
theorem norm_goeSignPrimitive_le {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    ‖goeSignPrimitive f x‖ ≤ (1 / 2) * ∫ t, ‖f t‖ := by
  unfold goeSignPrimitive
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
  filter_upwards with t
  rw [norm_mul, Real.norm_eq_abs (goeKernelSign x t)]
  exact mul_le_mul_of_nonneg_right (by unfold goeKernelSign; split_ifs <;> norm_num) (norm_nonneg _)

/-- `universalityperturbation3`: oddness of the sign primitive of an even function. -/
theorem goeSignPrimitive_neg_of_even {f : ℝ → ℝ} (hf : Integrable f)
    (hEven : ∀ t, f (-t) = f t) (x : ℝ) : goeSignPrimitive f (-x) = -goeSignPrimitive f x := by
  have hzero := goeSignPrimitive_zero_of_even hf hEven
  have h₁ (y : ℝ) : goeSignPrimitive f y = ∫ t in 0..y, f t := by
    simpa only [hzero, sub_zero] using goeSignPrimitive_sub_eq_intervalIntegral hf y 0
  rw [h₁, h₁]
  have h : (∫ t in 0..x, f t) = ∫ t in -x..0, f t := by
    simpa only [hEven, neg_zero] using (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := x))
  rw [h, intervalIntegral.integral_symm (a := -x) (b := 0)]

/-- `universalityperturbation3`: the sign primitive is linear under scaling. -/
theorem goeSignPrimitive_const_mul (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    goeSignPrimitive (fun t => a * f t) x = a * goeSignPrimitive f x := by
  unfold goeSignPrimitive
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

/-- `universalityperturbation3`: the sign primitive is linear on integrable tests. -/
theorem goeSignPrimitive_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    goeSignPrimitive (fun t => f t - g t) x = goeSignPrimitive f x - goeSignPrimitive g x := by
  change goeSignPrimitive (f - g) x = _
  rw [goeSignPrimitive_eq_integral_Iic (hf.sub hg), goeSignPrimitive_eq_integral_Iic hf,
    goeSignPrimitive_eq_integral_Iic hg]
  simp only [Pi.sub_apply]
  rw [integral_sub hf hg, integral_sub hf.integrableOn hg.integrableOn]
  ring

end LevyProbe
