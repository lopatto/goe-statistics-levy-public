module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic losses at the original T1 contour scales. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- At the source lower height and mesoscopic scale, the two contour
logarithms are bounded by the single dimension logarithm. -/
theorem deformedShiftT1_contour_power_bound
    {N δ ω h s B A₁ A₂ A₃ C₁ C₂ C₃ : ℝ}
    (hN₁ : 1 < N) (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hH : h ≤ 1)
    (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hA₁ : C₁ ≤ A₁) (hA₂ : C₂ ≤ A₂*N^(4*δ)) (hA₃ : C₃ ≤ A₃*|s| * N^δ) :
    let ell := 2*N^(4*δ-1)
    let q := N^(ω-1)
    ell ≤ q → q ≤ h →
    2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)+(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) ≤
      2*B*(6*A₁*N^(-ω/2)+(Real.log N+3)*A₂*N^(4*δ-ω)
        +(Real.log N+3)*(A₃*|s|)*N^(δ-ω/2)) := by
  intro ell q hEllQ hQh
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hEll : 0 < ell := by unfold ell; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hN _
  have hh : 0 < h := hq.trans_le hQh
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg hN₁.le
  have hLog₁ : Real.log (q/ell) ≤ Real.log N := by
    unfold q ell
    rw [Real.log_div (Real.rpow_pos_of_pos hN _).ne' (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN,Real.log_rpow hN]
    have hδL := mul_nonneg hδ hLogN
    have hL := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hω₁ : ω ≤ 1 := by
      by_contra! hp
      have hPower := (Real.rpow_lt_rpow_of_exponent_lt hN₁ (sub_pos.mpr hp))
      rw [Real.rpow_zero] at hPower
      exact (hPower.not_ge (hQh.trans hH))
    have hωL := mul_nonneg (sub_nonneg.mpr hω₁) hLogN
    nlinarith only [hδL,hL,hωL]
  have hLog₂ : Real.log (h/q) ≤ Real.log N := by
    rw [Real.log_div hh.ne' hq.ne']
    unfold q
    rw [Real.log_rpow hN]
    have hPos := mul_nonneg hω hLogN
    have hNeg := Real.log_nonpos hh.le hH
    nlinarith only [hPos,hNeg]
  have hQ : N*q = N^ω := by
    unfold q
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show (1:ℝ)+(ω-1)=ω by ring]
  have hSqrt : Real.sqrt (N*q) = N^(ω/2) := by
    rw [hQ,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  have h₁ : 6*C₁/Real.sqrt (N*q) ≤ 6*A₁*N^(-ω/2) := by
    rw [hSqrt,show -ω/2 = -(ω/2) by ring,Real.rpow_neg hN.le]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA₁ (by norm_num : (0:ℝ) ≤ 6)) (inv_nonneg.mpr (Real.rpow_nonneg hN.le (ω/2)))
  have h₂ : (Real.log (q/ell)+3)*C₂/(N*q) ≤ (Real.log N+3)*A₂*N^(4*δ-ω) := by
    have hMul : (Real.log (q/ell)+3)*C₂ ≤ (Real.log N+3)*(A₂*N^(4*δ)) :=
      mul_le_mul (add_le_add hLog₁ le_rfl) hA₂ hC₂ (by positivity)
    refine (div_le_div_of_nonneg_right hMul (show 0 ≤ N*q by positivity)).trans_eq ?_
    rw [hQ]
    simp only [mul_div_assoc,← Real.rpow_sub hN]
    ring
  have h₃ : (Real.log (h/q)+3)*C₃/Real.sqrt (N*q) ≤ (Real.log N+3)*(A₃*|s|)*N^(δ-ω/2) := by
    have hMul : (Real.log (h/q)+3)*C₃ ≤ (Real.log N+3)*(A₃*|s| * N^δ) :=
      mul_le_mul (add_le_add hLog₂ le_rfl) hA₃ hC₃ (by positivity)
    refine (div_le_div_of_nonneg_right hMul (Real.sqrt_nonneg (N*q))).trans_eq ?_
    rw [hSqrt]
    simp only [mul_div_assoc,← Real.rpow_sub hN]
    ring
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by positivity)

/-- A strict source-clock reserve gives uniform vanishing of the
paired T1 contour on a polynomial frequency interval. -/
theorem exists_eventually_deformedShiftT1_contour_decay
    {δ ω σ B A₁ A₂ A₃ : ℝ} (hω : 0 < ω) (hδω : 4*δ < ω)
    (hFreq : σ+δ < ω/2) (hB : 0 ≤ B) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      ∀ s : ℝ, |s| ≤ N^σ →
        2*B*(6*A₁*N^(-ω/2)+(Real.log N+3)*A₂*N^(4*δ-ω)
          +(Real.log N+3)*(A₃*|s|)*N^(δ-ω/2)) ≤ N^(-c) := by
  let m := min (ω/2) (min (ω-4*δ) (ω/2-(σ+δ)))
  let c := m/4
  have hm : 0 < m := lt_min (by positivity) (lt_min (sub_pos.mpr hδω) (sub_pos.mpr hFreq))
  have hc : 0 < c := by unfold c; positivity
  have hmc : m = 4*c := by unfold c; ring
  have hm₁ : m ≤ ω/2 := min_le_left _ _
  have hm₂ : m ≤ ω-4*δ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ ω/2-(σ+δ) := (min_le_right _ _).trans (min_le_right _ _)
  let C := 2*B*(6*A₁+A₂+A₃)
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogEv := hCast.eventually ((isLittleO_log_rpow_atTop hc).bound (by norm_num : 0 < (1:ℝ)/2))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hLogEv,eventually_shortRangeConstant_le_nat_rpow 6 hc,
    eventually_shortRangeConstant_le_nat_rpow C hc] with n hn hLogEv h6 hC
  intro N s hS
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (one_le_two.trans hn)
  have hN := zero_lt_one.trans_le hN₁
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hLog' : Real.log N ≤ (1/2)*N^c := by
    change ‖Real.log N‖ ≤ (1/2)*‖N^c‖ at hLogEv
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg hLogN,
      abs_of_nonneg (Real.rpow_nonneg hN.le c)] using hLogEv
  have hLog : Real.log N+3 ≤ N^c := by
    change (6:ℝ) ≤ N^c at h6
    linarith only [hLog',h6]
  have hPow (r : ℝ) : 0 ≤ N^r := Real.rpow_nonneg hN.le r
  have hMain₁ : N^(-ω/2) ≤ N^(-m) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₁])
  have hMain₂ : N^(4*δ-ω) ≤ N^(-m) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₂])
  have hMain₃ : |s| * N^(δ-ω/2) ≤ N^(-m) := calc
    _ ≤ N^σ*N^(δ-ω/2) := mul_le_mul_of_nonneg_right hS (hPow _)
    _ = N^(σ+(δ-ω/2)) := by rw [Real.rpow_add hN]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₃])
  have hGain : N^(-m) ≤ N^c*N^(-m) :=
    le_mul_of_one_le_left (hPow _) (Real.one_le_rpow hN₁ hc.le)
  calc
    _ ≤ C*(N^c*N^(-m)) := by
      unfold C
      rw [mul_assoc (2*B) (6*A₁+A₂+A₃) (N^c*N^(-m))]
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 2*B by positivity)
      calc
        _ = (6*A₁)*N^(-ω/2)+A₂*((Real.log N+3)*N^(4*δ-ω))+
            A₃*((Real.log N+3)*(|s| * N^(δ-ω/2))) := by ring
        _ ≤ (6*A₁)*(N^c*N^(-m))+A₂*(N^c*N^(-m))+A₃*(N^c*N^(-m)) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hMain₁.trans hGain) (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul hLog hMain₂ (hPow _) (hPow _)) hA₂))
            (mul_le_mul_of_nonneg_left (mul_le_mul hLog hMain₃ (by positivity) (hPow _)) hA₃)
        _ = _ := by ring
    _ ≤ N^c*(N^c*N^(-m)) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = N^(c+(c-m)) := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN,sub_eq_add_neg]
    _ ≤ N^(-c) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hmc,hc])

end LevyProbe
