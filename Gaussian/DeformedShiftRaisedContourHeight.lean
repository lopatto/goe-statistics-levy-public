module

public import Gaussian.LSYNativePaddedShiftClock
public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Raising the lower height only improves either central contour envelope. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace LevyProbe

private theorem log_div_antitone_positive {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    Real.log (p/b) ≤ Real.log (p/a) := by
  rw [Real.log_div hp.ne' (ha.trans_le hab).ne',Real.log_div hp.ne' ha.ne']
  exact sub_le_sub_left (Real.log_le_log ha hab) _

theorem deformedShiftT1_contour_envelope_lower_height_antitone
    {N ell ell' q h B C₁ C₂ C₃ : ℝ} (hN : 0 < N) (hEll : 0 < ell)
    (hEllEll' : ell ≤ ell') (hEllQ : ell' ≤ q) (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂) :
    2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell')+3)*C₂/(N*q)
      +(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) ≤
    2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)
      +(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) := by
  have hq := (hEll.trans_le hEllEll').trans_le hEllQ
  have hMain : (Real.log (q/ell')+3)*C₂/(N*q) ≤ (Real.log (q/ell)+3)*C₂/(N*q) := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (log_div_antitone_positive hq hEll hEllEll') (le_refl (3:ℝ))) hC₂)
    (show 0 ≤ N*q by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hMain) le_rfl) (by positivity)

theorem deformedShiftT2_inner_envelope_lower_height_antitone
    {N ell ell' q t h U V R : ℝ} (hN : 0 < N) (hEll : 0 < ell)
    (hEllEll' : ell ≤ ell') (hEllQ : ell' ≤ q) (hU : 0 ≤ U) (hR : 0 ≤ R) :
    U*(Real.log (q/ell')+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell')) ≤
    U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell)) := by
  have hq := (hEll.trans_le hEllEll').trans_le hEllQ
  have hLog : U*(Real.log (q/ell')+3)/q ≤ U*(Real.log (q/ell)+3)/q := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (log_div_antitone_positive hq hEll hEllEll') (le_refl (3:ℝ))) hU) hq.le
  have hS : Real.sqrt (N*ell) ≤ Real.sqrt (N*ell') := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEllEll' hN.le)
  have hTail := div_le_div_of_nonneg_left (show 0 ≤ 6*R by positivity)
    (show 0 < q*Real.sqrt (N*ell) by positivity) (mul_le_mul_of_nonneg_left hS hq.le)
  exact add_le_add (add_le_add hLog le_rfl) hTail

/-- The final source cutoff of exponent (5δ) is above the exact local
law floor and below the inverse-compressed heat scale. -/
theorem eventually_deformedShift_native_raised_height
    {δ ω₁ : ℝ} (hδ : 0 < δ) (hδω : 5*δ ≤ ω₁) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell := 2*N^(4*δ-1)
      let ε := N^(5*δ-1)
      0 < ell ∧ ell ≤ ε ∧ ε ≤ q := by
  have hω : 0 ≤ ω₁ := (show 0 ≤ 5*δ by positivity).trans hδω
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_shortRangeConstant_le_nat_rpow 2 hδ]
    with n hn hLarge
  intro N M q ell ε
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM := hN.trans_le hNM
  have hqEq : q = M^(ω₁-1)/(N/M) := Real.coe_toNNReal _ (by positivity)
  have hEllε : ell ≤ ε := calc
    _ ≤ N^δ*N^(4*δ-1) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hN.le _)
    _ = _ := by unfold ε; rw [← Real.rpow_add hN]; congr 1; ring
  refine ⟨by unfold ell; positivity,hEllε,?_⟩
  rw [hqEq]
  exact (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hδω _)).trans
    (lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω).1

end LevyProbe
