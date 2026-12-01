module

public import Gaussian.ShiftSmoothCutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An explicit smooth cutoff for the two GOE height scales. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace LevyProbe

/-- The same smooth bump at all dimensions satisfies the height-band and
derivative-integral requirements of the GOE Gaussian approximation. -/
theorem exists_scaledShiftHeightCutoff_bounds {q : ℝ} (hq : 0 < q) (hq' : q < 1/128) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let r := (n : ℝ)^(32*q-1)
      let H := (n : ℝ)^(-q)
      let χ := scaledShiftCutoff (H/2)
      r < H/2 ∧ ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∀ y, χ (-y) = χ y) ∧
      (∀ y ∈ Ioo (-(H/2)) (H/2), χ y = 1) ∧
      (∀ y ∉ Icc (-H) H, χ y = 0) ∧ χ H = 0 ∧
      (∀ y ∈ Icc r H, |χ y| ≤ 1) ∧
      (∀ y ∈ Icc r H, deriv χ y ≠ 0 → H/2 ≤ y) ∧
      (∫ y in r..H, |deriv χ y|) ≤ C := by
  obtain ⟨B, hB, hDer⟩ := exists_deriv_scaledShiftCutoff_le
  refine ⟨2*B, mul_pos zero_lt_two hB, ?_⟩
  have hGrow : Tendsto (fun n : ℕ => (n : ℝ)^(1-33*q)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1-33*q by linarith only [hq'])).comp tendsto_natCast_atTop_atTop
  filter_upwards [hGrow.eventually (eventually_gt_atTop (2 : ℝ)), eventually_gt_atTop (0 : ℕ)]
    with n hn hNnat
  intro r H χ
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hNnat
  have hr : 0 < r := Real.rpow_pos_of_pos hN _
  have hH : 0 < H := Real.rpow_pos_of_pos hN _
  have hRatio : H/r = N^(1-33*q) := by
    dsimp only [H,r,N]
    rw [← Real.rpow_sub hN, show -q-(32*q-1)=1-33*q by ring]
  have hrH : r < H/2 := by
    have h := (lt_div_iff₀ hr).mp (hRatio.symm ▸ hn)
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simpa only [mul_comm r] using h
  have hrH' : r ≤ H := hrH.le.trans (by linarith only [hH])
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff (H/2)).of_le (by simp)
  refine ⟨hrH, hχ, hasCompactSupport_scaledShiftCutoff (half_pos hH),
    even_scaledShiftCutoff (H/2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact scaledShiftCutoff_eq_one (half_pos hH) (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  · intro y hy
    change scaledShiftCutoff (H/2) y = 0
    apply scaledShiftCutoff_eq_zero (half_pos hH)
    have h : H ≤ |y| := le_of_not_ge (fun h => hy (abs_le.mp h))
    linarith only [h]
  · apply scaledShiftCutoff_eq_zero (half_pos hH)
    rw [abs_of_pos hH]
    linarith
  · intro y _
    rw [abs_of_nonneg (scaledShiftCutoff_mem_Icc (H/2) y).1]
    exact (scaledShiftCutoff_mem_Icc (H/2) y).2
  · intro y hy hd
    by_contra! hy'
    have he := eventuallyEq_one_scaledShiftCutoff (half_pos hH)
      ((abs_of_nonneg (hr.le.trans hy.1)).symm ▸ hy')
    exact hd (by change deriv (scaledShiftCutoff (H/2)) y = 0; rw [he.deriv_eq, deriv_const])
  · have hI : IntervalIntegrable (fun y => |deriv χ y|) volume r H :=
      hχ.continuous_deriv_one.abs.intervalIntegrable r H
    calc
      _ ≤ ∫ _y : ℝ in r..H, B/(H/2) :=
        intervalIntegral.integral_mono_on hrH' hI intervalIntegrable_const
          (fun y _ => hDer (H/2) (half_pos hH) y)
      _ = (H-r)*(B/(H/2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ H*(B/(H/2)) :=
        mul_le_mul_of_nonneg_right (sub_le_self H hr.le) (by positivity)
      _ = 2*B := by field_simp [hH.ne']

end LevyProbe
