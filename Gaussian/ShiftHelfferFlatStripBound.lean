module

public import Gaussian.ShiftHelfferHolomorphicStrip

/-! The direct intermediate strip bound before horizontal integration by parts. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- On the flat-cutoff strip the twice-normalized almost analytic
derivative is exactly iη times the test's second derivative. -/
theorem norm_integral_interval_helfferDbarTwice_mul_flat_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hNonreal : ∀ y ∈ [[r,H]], y ≠ 0)
    (hχ : ∀ y ∈ [[r,H]], χ y = 1) (hχ' : ∀ y ∈ [[r,H]], deriv χ y = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {A : ℝ → ℝ} (hA : IntervalIntegrable (fun y => |y| * A y) volume r H)
    (hBounds : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ A y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y*K x y‖ ≤
      (∫ x in a..b, |deriv (deriv f) x|)*(∫ y in r..H, |y| * A y) := by
  intro K
  let f₂ := deriv (deriv f)
  let L₂ := ∫ x in a..b, |f₂ x|
  let T (y x : ℝ) := Complex.I*(y : ℂ)*Complex.ofReal (f₂ x)*K x y
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf₂ : Continuous f₂ := hf'.continuous_deriv_one
  have hEq (y : ℝ) (hy : y ∈ [[r,H]]) :
      (∫ x in a..b, helfferDbarTwice f χ x y*K x y) = ∫ x in a..b, T y x := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [T,f₂,helfferDbarTwice,hχ y hy,hχ' y hy,Complex.ofReal_one,Complex.ofReal_zero,
      mul_one,mul_zero,add_zero]
  rw [intervalIntegral.integral_congr hEq]
  have hSpec : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)+(p.1 : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have hC : ContinuousOn (fun p : ℝ × ℝ => K p.2 p.1) ([[r,H]] ×ˢ [[a,b]]) := by
    apply hF.continuousOn.comp hSpec.continuousOn
    intro p hp
    simpa [Complex.mul_im] using hNonreal p.1 hp.1
  have hL : ContinuousOn (uncurry T) ([[r,H]] ×ˢ [[a,b]]) := by
    have h := ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp (continuous_fst (Y := ℝ)))).mul
      (Complex.continuous_ofReal.comp (hf₂.comp (continuous_snd (X := ℝ))))
    exact h.continuousOn.mul hC
  have hTi := intervalIntegrable_integral_of_continuousOn_rectangle hab hL
  have hNorm (y : ℝ) (hy : y ∈ [[r,H]]) :
      ‖∫ x in a..b, T y x‖ ≤ L₂*(|y| * A y) := by
    have hT : ContinuousOn (T y) [[a,b]] :=
      hL.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy,hx⟩)
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    change (∫ x in a..b, ‖T y x‖) ≤ (∫ x in a..b, |f₂ x|) * (|y| * A y)
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hab hT.norm.intervalIntegrable
      ((hf₂.abs.mul continuous_const).intervalIntegrable _ _) fun x hx => ?_
    have hx' : x ∈ [[a,b]] := by rwa [uIcc_of_le hab]
    have h := mul_le_mul_of_nonneg_left (hBounds x hx' y hy) (mul_nonneg (abs_nonneg y) (abs_nonneg (f₂ x)))
    simpa only [T,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,
      mul_left_comm] using h
  refine (intervalIntegral.norm_integral_le_integral_norm hrH).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hrH hTi.norm (hA.const_mul L₂)
    (fun y hy => hNorm y (by rwa [uIcc_of_le hrH]))

end LevyProbe
