module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original small time absorbs the logarithmic loss of the high strip. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Real

namespace LevyProbe

/-- The high contour derivative bound of order sqrt(t) log(N)^4 yields
an inverse power after integration over the growing vertical cutoff. -/
theorem exists_eventually_shiftHighHorizontal_power
    {δ h P B D : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hP : 0 < P) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let R := N^P
      h ≤ 2*R ∧ ∀ t r K : ℝ, 0 ≤ t → 0 ≤ r → r ≤ 1 → t ≤ N^(-δ)*r^2 →
        0 ≤ K → K ≤ D*Real.sqrt t*(Real.log N)^4 →
        2*B*K*Real.log (2*R/h) ≤ N^(-c) := by
  let c := δ/8
  let C := P+|Real.log (2/h)|
  let E := 2*B*D*C
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := ((Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1)
  have hTrend := ((isLittleO_log_rpow_rpow_atTop (5:ℝ) (show 0 < δ/4 by positivity)).comp_tendsto hNat).bound
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hLog,hTrend,eventually_shortRangeConstant_le_nat_rpow E hc,
    eventually_shortRangeConstant_le_nat_rpow (h/2) hP] with n hn hLog hTrend hEase hHeight
  intro N R
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hLog₀ : 0 ≤ Real.log N := zero_le_one.trans hLog
  have hHR : h ≤ 2*R := by
    change h/2 ≤ R at hHeight
    linarith only [hHeight]
  have hLogEq : Real.log (2*R/h) = P*Real.log N+Real.log (2/h) := by
    rw [Real.log_div (by positivity) hh.ne',Real.log_mul (by norm_num) hR.ne',
      Real.log_div (by norm_num) hh.ne']
    unfold R
    rw [Real.log_rpow hN]
    ring
  have hLogBound : Real.log (2*R/h) ≤ C*Real.log N := by
    rw [hLogEq]
    have hConst : Real.log (2/h) ≤ |Real.log (2/h)| * Real.log N :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hLog)
    unfold C
    linarith only [hConst]
  have hLogPow : (Real.log N)^5 ≤ N^(δ/4) := by
    change ‖(Real.log N)^(5:ℝ)‖ ≤ 1*‖N^(δ/4)‖ at hTrend
    rwa [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hLog₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN.le _),one_mul] at hTrend
  refine ⟨hHR,?_⟩
  intro t r K ht hr hr₁ hT hK hDeriv
  have hSqrt : Real.sqrt t ≤ N^(-δ/2) := calc
    _ ≤ Real.sqrt (N^(-δ)) := Real.sqrt_le_sqrt (hT.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr₁ 2) (by positivity)).trans_eq (by simp)))
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]; congr 1; ring
  have hK' : K ≤ D*N^(-δ/2)*(Real.log N)^4 := hDeriv.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt hD) (by positivity))
  calc
    _ ≤ 2*B*((D*N^(-δ/2)*(Real.log N)^4)*(C*Real.log N)) := (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hK' hLogBound
        (Real.log_nonneg ((one_le_div hh).2 hHR)) (by positivity)) (by positivity))
    _ = E*(N^(-δ/2)*(Real.log N)^5) := by unfold E; ring
    _ ≤ E*(N^(-δ/2)*N^(δ/4)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hLogPow (by positivity)) (by unfold E; positivity)
    _ ≤ N^c*(N^(-δ/2)*N^(δ/4)) := mul_le_mul_of_nonneg_right hEase (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN]
      congr 1
      unfold c
      ring

end LevyProbe
