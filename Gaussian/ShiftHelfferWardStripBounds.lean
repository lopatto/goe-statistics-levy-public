module

public import Gaussian.ShiftHelfferFlatStripBound
public import Gaussian.ShiftHelfferHolomorphicStripBound
public import Gaussian.ShiftDeletionHeightIntegrals

/-! The two integrations at the Ward rate mirror the split of LSY (6.71)
and (6.72). The horizontal edges keep their cutoff factors. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval

namespace LevyProbe

private theorem continuousOn_wardDeletionEnvelope {C r H : ℝ} (hr : 0 < r) (hrH : r ≤ H) :
    ContinuousOn (fun y : ℝ => Real.sqrt (C/y^3)) [[r,H]] := by
  apply Real.continuous_sqrt.comp_continuousOn
  exact continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => by
    rw [uIcc_of_le hrH] at hy
    exact (pow_pos (hr.trans_le hy.1) 3).ne')

/-- The flat part below the balancing height costs the L¹ second
derivative times the square root of the upper height. -/
theorem norm_integral_interval_helfferDbarTwice_mul_flat_ward_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a b r H : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H)
    (hχ : ∀ y ∈ [[r,H]], χ y = 1) (hχ' : ∀ y ∈ [[r,H]], deriv χ y = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ Real.sqrt (C/y^3)) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y*K x y‖ ≤
      (∫ x in a..b, |deriv (deriv f) x|)*(2*Real.sqrt C*Real.sqrt H) := by
  intro K
  have hy₀ (y : ℝ) (hy : y ∈ [[r,H]]) : 0 < y := by
    rw [uIcc_of_le hrH] at hy
    exact hr.trans_le hy.1
  have hA := continuousOn_wardDeletionEnvelope (C := C) hr hrH
  have hAi : IntervalIntegrable (fun y => |y| * Real.sqrt (C/y^3)) volume r H :=
    (continuous_abs.continuousOn.mul hA).intervalIntegrable
  have h := norm_integral_interval_helfferDbarTwice_mul_flat_le hf hab hrH
    (fun y hy => (hy₀ y hy).ne') hχ hχ' hF hAi hBound
  dsimp only at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _))
  rw [show (∫ y in r..H, |y| *Real.sqrt (C/y^3)) = ∫ y in r..H, y*Real.sqrt (C/y^3) by
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [abs_of_pos (hy₀ y hy)] ]
  rw [intervalIntegral_height_mul_sqrt_div_height_cube hC hr hrH]
  linarith only [mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg r)]

/-- Above the balancing height, integration by parts charges the first
derivative and the cutoff derivative instead of the second derivative. -/
theorem norm_integral_interval_helfferDbarTwice_mul_holomorphic_ward_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hχ₁ : ∀ y ∈ [[r,H]], |χ y| ≤ 1)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ Real.sqrt (C/y^3)) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y*K x y‖ ≤
      (∫ x in a..b, |deriv f x|)*(4*Real.sqrt C/Real.sqrt r) +
        (∫ x in a..b, |f x|)*(∫ y in r..H, |deriv χ y| *Real.sqrt (C/y^3)) := by
  intro K
  let A (y : ℝ) := Real.sqrt (C/y^3)
  have hy₀ (y : ℝ) (hy : y ∈ [[r,H]]) : 0 < y := by
    rw [uIcc_of_le hrH] at hy
    exact hr.trans_le hy.1
  have hA : ContinuousOn A [[r,H]] := continuousOn_wardDeletionEnvelope hr hrH
  have hAi : IntervalIntegrable (fun y => |χ y| * A y) volume r H :=
    (hχ.continuous.abs.continuousOn.mul hA).intervalIntegrable
  have hBi : IntervalIntegrable (fun y => |deriv χ y| * A y) volume r H :=
    (hχ.continuous_deriv_one.abs.continuousOn.mul hA).intervalIntegrable
  have h := norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_le hf hχ hab hrH
    (fun y hy => (hy₀ y hy).ne') ha hb hF hAi hBi
    (fun x hx y hy _ => hBound x hx y hy) (fun x hx y hy _ => hBound x hx y hy)
  dsimp only at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)) le_rfl)
  have hIntegral : (∫ y in r..H, |χ y| *A y) ≤ 2*Real.sqrt C/Real.sqrt r := by
    refine (intervalIntegral.integral_mono_on hrH hAi hA.intervalIntegrable fun y hy => ?_).trans ?_
    · have hy' : y ∈ [[r,H]] := by rwa [uIcc_of_le hrH]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hχ₁ y hy')
    · unfold A
      rw [intervalIntegral_sqrt_div_height_cube hC hr hrH,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hEdge (y : ℝ) (hy : y ∈ [[r,H]]) : |y*χ y| *A y ≤ Real.sqrt C/Real.sqrt r := by
    have hy' : r ≤ y := ((uIcc_of_le hrH ▸ hy) : y ∈ Icc r H).1
    rw [abs_mul,abs_of_pos (hy₀ y hy)]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hy₀ y hy).le (hχ₁ y hy))
      (Real.sqrt_nonneg _)).trans ?_
    change y*Real.sqrt (C/y^3) ≤ _
    rw [height_mul_sqrt_div_height_cube_eq hC (hy₀ y hy),show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,
      Real.rpow_neg (hy₀ y hy).le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt hy'))
      (Real.sqrt_nonneg _)
  exact (add_le_add (add_le_add hIntegral (hEdge r left_mem_uIcc)) (hEdge H right_mem_uIcc)).trans_eq
    (by ring)

end LevyProbe
