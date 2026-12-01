module

public import Gaussian.DeformedShiftT1ContourPowers
public import Gaussian.LSYNativePaddedShiftClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The T1 bound at the exact native preimage of the padded clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace LevyProbe

private theorem log_height_ratio_add_three_div_antitone
    {ell q₀ q : ℝ} (hEll : 0 < ell) (hEllQ₀ : ell ≤ q₀) (hQ : q₀ ≤ q) :
    (Real.log (q/ell)+3)/q ≤ (Real.log (q₀/ell)+3)/q₀ := by
  have hq₀ := hEll.trans_le hEllQ₀
  have hq := hq₀.trans_le hQ
  have hr : 1 ≤ q/q₀ := (one_le_div hq₀).mpr hQ
  have hLog₀ := Real.log_nonneg ((one_le_div hEll).mpr hEllQ₀)
  have hLog := Real.log_le_sub_one_of_pos (div_pos hq hq₀)
  have hExp : Real.log (q/ell) = Real.log (q₀/ell)+Real.log (q/q₀) := by
    rw [Real.log_div hq.ne' hEll.ne',Real.log_div hq₀.ne' hEll.ne',Real.log_div hq.ne' hq₀.ne']
    ring
  have hProduct := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ Real.log (q₀/ell)+2 by linarith)
  refine (div_le_iff₀ hq).mpr ?_
  calc
    Real.log (q/ell)+3 ≤ (q/q₀)*(Real.log (q₀/ell)+3) := by
      rw [hExp]
      nlinarith only [hLog,hProduct]
    _ = (Real.log (q₀/ell)+3)/q₀*q := by ring

/-- Replacing the mesoscopic splitting height by a larger one improves
all three terms in the T1 contour envelope. -/
theorem deformedShiftT1_contour_envelope_antitone
    {N ell q₀ q h B C₁ C₂ C₃ : ℝ} (hN : 0 < N) (hEll : 0 < ell)
    (hEllQ₀ : ell ≤ q₀) (hQ : q₀ ≤ q) (hQh : q ≤ h) (hB : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)
      +(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) ≤
    2*B*(6*C₁/Real.sqrt (N*q₀)+(Real.log (q₀/ell)+3)*C₂/(N*q₀)
      +(Real.log (h/q₀)+3)*C₃/Real.sqrt (N*q₀)) := by
  have hq₀ := hEll.trans_le hEllQ₀
  have hq := hq₀.trans_le hQ
  have hh := hq.trans_le hQh
  have hS₀ : 0 < Real.sqrt (N*q₀) := Real.sqrt_pos_of_pos (mul_pos hN hq₀)
  have hS : Real.sqrt (N*q₀) ≤ Real.sqrt (N*q) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ hN.le)
  have hL : Real.log (h/q) ≤ Real.log (h/q₀) := by
    rw [Real.log_div hh.ne' hq.ne',Real.log_div hh.ne' hq₀.ne']
    exact sub_le_sub_left (Real.log_le_log hq₀ hQ) _
  have hL₀ : 0 ≤ Real.log (h/q₀)+3 := by
    have h' := Real.log_nonneg ((one_le_div hq₀).mpr (hQ.trans hQh))
    linarith only [h']
  have h₁ : 6*C₁/Real.sqrt (N*q) ≤ 6*C₁/Real.sqrt (N*q₀) :=
    div_le_div_of_nonneg_left (by positivity) hS₀ hS
  have h₂ : (Real.log (q/ell)+3)*C₂/(N*q) ≤ (Real.log (q₀/ell)+3)*C₂/(N*q₀) := by
    calc
      _ = (C₂/N)*((Real.log (q/ell)+3)/q) := by ring
      _ ≤ (C₂/N)*((Real.log (q₀/ell)+3)/q₀) :=
        mul_le_mul_of_nonneg_left (log_height_ratio_add_three_div_antitone hEll hEllQ₀ hQ) (by positivity)
      _ = _ := by ring
  have h₃ : (Real.log (h/q)+3)*C₃/Real.sqrt (N*q) ≤ (Real.log (h/q₀)+3)*C₃/Real.sqrt (N*q₀) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add hL le_rfl) hC₃) (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL₀ hC₃) hS₀ hS)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by positivity)

/-- Use the source inverse-compressed padded clock in the paired T1
bound, uniformly over all frequencies in the source polynomial window. -/
theorem exists_eventually_deformedShiftT1_nativePreimage_contour_power
    {δ ω σ B A₁ A₂ A₃ : ℝ} (hδ : 0 ≤ δ) (hω : 0 < ω) (hδω : 4*δ < ω)
    (hFreq : σ+δ < ω/2) (hB : 0 ≤ B) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let ell := 2*N^(4*δ-1)
      let q := (Real.toNNReal (M^(ω-1)/(N/M)):ℝ)
      0 < ell ∧ ell ≤ q ∧
      ∀ h s C₁ C₂ C₃ : ℝ, q ≤ h → h ≤ 1 → |s| ≤ N^σ →
        0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → C₁ ≤ A₁ → C₂ ≤ A₂*N^(4*δ) → C₃ ≤ A₃ * |s| * N^δ →
        2*B*(6*C₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*C₂/(N*q)
          +(Real.log (h/q)+3)*C₃/Real.sqrt (N*q)) ≤ N^(-c) := by
  obtain ⟨c,hc,hPower⟩ := exists_eventually_deformedShiftT1_contour_decay hω hδω hFreq hB hA₁ hA₂ hA₃
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hPower,eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hδω)]
    with n hn hPower hLow
  intro N M ell q
  let q₀ := N^(ω-1)
  have hN₁ : 1 < N := by unfold N; exact_mod_cast (show 1 < n by omega)
  have hN := zero_lt_one.trans hN₁
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM := hN.trans_le hNM
  have hqEq : q = M^(ω-1)/(N/M) := Real.coe_toNNReal _ (by positivity)
  have hqLo : q₀ ≤ q := by
    rw [hqEq]
    exact (lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω.le).1
  have hEll : 0 < ell := by unfold ell; positivity
  have hEllQ₀ : ell ≤ q₀ := by
    unfold ell q₀
    calc
      _ ≤ N^(ω-4*δ)*N^(4*δ-1) :=
        mul_le_mul_of_nonneg_right hLow (Real.rpow_nonneg hN.le _)
      _ = N^(ω-1) := by rw [← Real.rpow_add hN]; congr 1; ring
  refine ⟨hEll,hEllQ₀.trans hqLo,?_⟩
  intro h s C₁ C₂ C₃ hQh hH hs hC₁ hC₂ hC₃ hA₁' hA₂' hA₃'
  exact (deformedShiftT1_contour_envelope_antitone hN hEll hEllQ₀ hqLo hQh hB hC₁ hC₂ hC₃).trans
    ((deformedShiftT1_contour_power_bound hN₁ hδ hω.le hH hB hC₂ hC₃ hA₁' hA₂' hA₃'
      hEllQ₀ (hqLo.trans hQh)).trans (hPower s hs))

end LevyProbe
