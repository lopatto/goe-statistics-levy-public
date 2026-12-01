module

public import Gaussian.ShiftHelfferFlatStripBound
public import Gaussian.ShiftHelfferHolomorphicStripBound

/-! Cutting off the compactified phase in energy separates the native
derivative from the distant derivative at its natural error scale. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- Each horizontal subrectangle retains the original integration order. -/
theorem integral_interval_rect_split_horizontal
    {F : ℝ → ℝ → ℂ} {a b c d r H : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hrH : r ≤ H)
    (hF : ContinuousOn (uncurry F) ([[r,H]] ×ˢ [[a,b]])) :
    (∫ y in r..H, ∫ x in a..b, F y x) =
      (∫ y in r..H, ∫ x in a..c, F y x) +
        (∫ y in r..H, ∫ x in c..d, F y x) +
        (∫ y in r..H, ∫ x in d..b, F y x) := by
  have hab := hac.trans (hcd.trans hdb)
  have hSub (e f : ℝ) (ha : a ≤ e) (hf : f ≤ b) (hef : e ≤ f) :
      ContinuousOn (uncurry F) ([[r,H]] ×ˢ [[e,f]]) :=
    hF.mono (fun p hp => ⟨hp.1,by
      rw [uIcc_of_le hab]
      have hP := hp.2
      rw [uIcc_of_le hef] at hP
      exact ⟨ha.trans hP.1,hP.2.trans hf⟩⟩)
  have hL := hSub a c le_rfl (hcd.trans hdb) hac
  have hM := hSub c d hac hdb hcd
  have hR := hSub d b (hac.trans hcd) le_rfl hdb
  have hLI := intervalIntegrable_integral_of_continuousOn_rectangle hac hL
  have hMI := intervalIntegrable_integral_of_continuousOn_rectangle hcd hM
  have hRI := intervalIntegrable_integral_of_continuousOn_rectangle hdb hR
  have hEq (y : ℝ) (hy : y ∈ [[r,H]]) : (∫ x in a..b, F y x) =
      (∫ x in a..c, F y x)+(∫ x in c..d, F y x)+(∫ x in d..b, F y x) := by
    have hCy (e f : ℝ) (h : ContinuousOn (uncurry F) ([[r,H]] ×ˢ [[e,f]])) :
        IntervalIntegrable (F y) volume e f :=
      (h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hy,hx⟩)).intervalIntegrable
    rw [intervalIntegral.integral_add_adjacent_intervals (hCy a c hL) (hCy c d hM),
      intervalIntegral.integral_add_adjacent_intervals
        (hCy a d (hSub a d le_rfl hdb (hac.trans hcd))) (hCy d b hR)]
  rw [intervalIntegral.integral_congr hEq,intervalIntegral.integral_add (hLI.add hMI) hRI,
    intervalIntegral.integral_add hLI hMI]

/-- A reciprocal-height cap costs only the second derivative's mass times
the vertical width in a flat-cutoff rectangle. -/
theorem norm_integral_interval_helfferDbarTwice_mul_flat_rank_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a b r H : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H)
    (hχ : ∀ y ∈ [[r,H]], χ y = 1) (hχ' : ∀ y ∈ [[r,H]], deriv χ y = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {B : ℝ} (hBound : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]],
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ B/y) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    ‖∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y*K x y‖ ≤
      (∫ x in a..b, |deriv (deriv f) x|)*(B*(H-r)) := by
  intro K
  have hy₀ (y : ℝ) (hy : y ∈ [[r,H]]) : 0 < y := by
    rw [uIcc_of_le hrH] at hy
    exact hr.trans_le hy.1
  have hEq (y : ℝ) (hy : y ∈ [[r,H]]) : |y| *(B/y) = B := by
    rw [abs_of_pos (hy₀ y hy),← mul_div_assoc,mul_div_cancel_left₀ _ (hy₀ y hy).ne']
  have hA : IntervalIntegrable (fun y => |y| *(B/y)) volume r H :=
    (intervalIntegrable_congr (fun y hy => hEq y (uIoc_subset_uIcc hy))).2 intervalIntegrable_const
  have h := norm_integral_interval_helfferDbarTwice_mul_flat_le hf hab hrH
    (fun y hy => (hy₀ y hy).ne') hχ hχ' hF hA hBound
  dsimp only at h
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_congr hEq,intervalIntegral.integral_const,smul_eq_mul]
  ring

end LevyProbe
