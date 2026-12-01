module

public import Gaussian.DeformedShiftVarianceContourLogTail
public import Gaussian.DeformedShiftVarianceContourAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The logarithmic kernel is holomorphic in both nonreal arguments.
The strict Ward inequality fixes the same logarithmic branch on every
sign pair. -/

@[expose] public section
noncomputable section

open Set Function

namespace LevyProbe

theorem analyticOnNhd_uncurry_deformedShiftVarianceContourLog
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    AnalyticOnNhd ℂ (uncurry (deformedShiftVarianceContourLog u t)) (S ×ˢ S) := by
  intro S
  let B (p : ℂ × ℂ) := deformedShiftSubordinateProductTrace u t p.1 p.2
  let A (p : ℂ × ℂ) := 1-(t:ℂ)*B p
  have hB : AnalyticOnNhd ℂ B (S ×ˢ S) := analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  have hA : AnalyticOnNhd ℂ A (S ×ˢ S) :=
    (analyticOnNhd_const (v:=(1:ℂ))).sub ((analyticOnNhd_const (v:=(t:ℂ))).mul hB)
  change AnalyticOnNhd ℂ (fun p => Complex.log (A p)) (S ×ˢ S)
  apply hA.clog
  intro p hp
  have hW := norm_scaled_deformedShiftSubordinateProductTrace_lt_one hn u ht hp.1 hp.2
  have hRe := Complex.re_le_norm ((t:ℂ)*B p)
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < (1-(t:ℂ)*B p).re
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr (hRe.trans_lt hW)

theorem deformedShiftVarianceContourLog_symm {n : ℕ} (u : UpperEntries n) (t : ℝ) (z w : ℂ) :
    deformedShiftVarianceContourLog u t z w = deformedShiftVarianceContourLog u t w z := by
  unfold deformedShiftVarianceContourLog deformedShiftSubordinateProductTrace
  simp only [mul_comm (deformedShiftSubordinatePole u t z _) (deformedShiftSubordinatePole u t w _)]

theorem norm_deformedShiftVarianceContourLog_le_of_abs_height
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t H : ℝ} (ht : 0 < t) (hH : 0 < H)
    {z w : ℂ} (hz : H ≤ |z.im|) (hw : w.im ≠ 0) (htH : 2*Real.sqrt t ≤ H) :
    ‖deformedShiftVarianceContourLog u t z w‖ ≤ (3/2)*Real.sqrt t/H := by
  have hz₀ := abs_pos.mp (hH.trans_le hz)
  have ht₀ := Real.sqrt_pos.mpr ht
  have hB := norm_deformedShiftSubordinateProductTrace_le_inv_height_sqrt_time hn u ht hz₀ hw
  have hB' : ‖(t:ℂ)*deformedShiftSubordinateProductTrace u t z w‖ ≤ Real.sqrt t/H := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    calc
      _ ≤ t*(|z.im| *Real.sqrt t)⁻¹ := mul_le_mul_of_nonneg_left hB ht.le
      _ = Real.sqrt t/|z.im| := by
        field_simp [(abs_pos.mpr hz₀).ne',ht₀.ne']
        rw [Real.sq_sqrt ht.le]
      _ ≤ _ := div_le_div_of_nonneg_left ht₀.le hH hz
  have hSmall := hB'.trans ((div_le_iff₀ hH).mpr (by linarith only [htH] : Real.sqrt t ≤ (1/2)*H))
  refine (norm_deformedShiftVarianceContourLog_le_of_scaled_trace_le_half u t z w hSmall).trans ?_
  exact (mul_le_mul_of_nonneg_left hB' (by norm_num : (0:ℝ)≤3/2)).trans_eq (by ring)

end LevyProbe
