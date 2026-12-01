module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contour height scales at the inverse-compressed native clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The padded mesoscopic clock in native units is bounded below by
the nominal native power. This bound suffices for the two logarithms
and both time factors in the inner–outer T2 estimate. -/
theorem deformedShiftT2_native_height_scales {N ω₁ δ q h : ℝ}
    (hN₁ : 1 ≤ N) (hω₁ : 0 < ω₁) (hδ : 0 ≤ δ) :
    let ω₃ := 9*ω₁/5
    let ell := 2*N^(4*δ-1)
    let t := N^(ω₃-1)
    N^(ω₁-1) ≤ q → ell ≤ q → q ≤ t → t ≤ h → h ≤ 1 →
    0 < ell ∧ 0 < q ∧ 0 < t ∧
    (0 ≤ Real.log (q/ell) ∧ Real.log (q/ell) ≤ Real.log N) ∧
    (0 ≤ Real.log (h/q) ∧ Real.log (h/q) ≤ Real.log N) ∧
    (0 ≤ Real.log (h/t) ∧ Real.log (h/t) ≤ Real.log N) ∧
    N^δ/Real.sqrt (N*ell) ≤ 1 ∧
    Real.sqrt (t/N)/q ≤ N^(-ω₁/10) ∧
    Real.sqrt (t/N)/t ≤ N^(-ω₁/10) := by
  intro ω₃ ell t hQLo hEllQ hQT hTh hH
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hEll : 0 < ell := by unfold ell; positivity
  have hq : 0 < q := hEll.trans_le hEllQ
  have ht : 0 < t := hq.trans_le hQT
  have hh : 0 < h := ht.trans_le hTh
  have hω₃ : 0 < ω₃ := by unfold ω₃; positivity
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hL₁ : Real.log (q/ell) ≤ Real.log N := by
    rw [Real.log_div hq.ne' hEll.ne']
    have hLogQ := Real.log_nonpos hq.le (hQT.trans (hTh.trans hH))
    have hLogTwo := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hD := mul_nonneg hδ hLogN
    unfold ell
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN]
    nlinarith only [hLogQ,hLogTwo,hD]
  have hL₂ : Real.log (h/q) ≤ Real.log N := by
    rw [Real.log_div hh.ne' hq.ne']
    have hLogH := Real.log_nonpos hh.le hH
    have hL := Real.log_le_log (Real.rpow_pos_of_pos hN (ω₁-1)) hQLo
    rw [Real.log_rpow hN] at hL
    nlinarith only [hLogH,hL,mul_nonneg hω₁.le hLogN]
  have hL₃ : Real.log (h/t) ≤ Real.log N := by
    rw [Real.log_div hh.ne' ht.ne']
    have hLogH := Real.log_nonpos hh.le hH
    unfold t
    rw [Real.log_rpow hN]
    nlinarith only [hLogH,mul_nonneg hω₃.le hLogN]
  have hNear : N^δ/Real.sqrt (N*ell) ≤ 1 := by
    have hEllEq : N*ell = 2*N^(4*δ) := by
      unfold ell
      calc
        _ = 2*(N*N^(4*δ-1)) := by ring
        _ = _ := by
          nth_rw 1 [← Real.rpow_one N]
          rw [← Real.rpow_add hN,show (1:ℝ)+(4*δ-1)=4*δ by ring]
    have hRoot : Real.sqrt (N*ell) = Real.sqrt 2*N^(2*δ) := by
      rw [hEllEq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      congr 2
      ring
    have hPow : N^δ ≤ N^(2*δ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])
    apply (div_le_one (Real.sqrt_pos.mpr (mul_pos hN hEll))).mpr
    rw [hRoot]
    exact hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)))
  have hRootT : Real.sqrt (t/N) = N^(ω₃/2-1) := by
    unfold t
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_sub hN,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  have hQt : Real.sqrt (t/N)/q ≤ N^(-ω₁/10) := by
    rw [hRootT]
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _)
      (Real.rpow_pos_of_pos hN _) hQLo).trans_eq ?_
    rw [← Real.rpow_sub hN]
    congr 1
    unfold ω₃
    ring
  have hTt : Real.sqrt (t/N)/t ≤ N^(-ω₁/10) := by
    rw [hRootT]
    unfold t
    rw [← Real.rpow_sub hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by unfold ω₃; linarith only [hω₁])
  refine ⟨hEll,hq,ht,⟨Real.log_nonneg ((one_le_div hEll).mpr hEllQ),hL₁⟩,
    ⟨Real.log_nonneg ((one_le_div hq).mpr (hQT.trans hTh)),hL₂⟩,
    ⟨Real.log_nonneg ((one_le_div ht).mpr hTh),hL₃⟩,hNear,hQt,hTt⟩

end LevyProbe
