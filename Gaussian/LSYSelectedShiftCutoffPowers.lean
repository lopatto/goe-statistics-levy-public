module

public import Gaussian.ShortRangeNativeVarianceClock
public import Gaussian.ShortRangeOmittedScales

/-! The smooth cutoff fits inside the selected near row with a full label collar. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- Any smaller positive cutoff gain fits inside the actual floored near
window. The integer collar has enough room that a microscopic displacement
cannot bring its boundary into the support. -/
theorem eventually_lsy_selectedShift_cutoff_powers {ω₁ κ εcut ξ C : ℝ}
    (hω₁ : 0 < ω₁) (hκ : 0 < κ) (hGap : κ < εcut)
    (hDisp : ξ < ω₁+κ) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let L := N^(ω₁+κ)
      let r := L/N
      let inner := ⌊L⌋₊
      let guard := ⌊4*L⌋₊
      let outer := ⌊N^(ω₁+εcut)⌋₊
      0 < r ∧ N^(ω₁-1) ≤ r ∧ 0 < inner ∧ L/2 ≤ (inner:ℝ) ∧
      (inner:ℝ) ≤ L ∧ inner ≤ guard ∧ 3*L ≤ (guard:ℝ) ∧ guard ≤ outer ∧
      (guard:ℝ) ≤ 4*L ∧ C*N^(ξ-1) ≤ r := by
  have hExp : 0 < ω₁+κ := add_pos hω₁ hκ
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 2 hExp,
    eventually_shortRangeConstant_le_nat_rpow 4 (sub_pos.mpr hGap),
    eventually_shortRangeConstant_le_nat_rpow C (sub_pos.mpr hDisp)] with n hn hL hWide hSmall
  intro N L r inner guard outer
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hL₂ : 2 ≤ L := hL
  have hL₀ : 0 ≤ L := zero_le_two.trans hL₂
  have hr : 0 < r := div_pos (zero_lt_two.trans_le hL₂) hN
  have hInnerLo : L/2 ≤ (inner:ℝ) := half_le_natFloor_of_two_le hL₂
  have hInnerHi : (inner:ℝ) ≤ L := Nat.floor_le hL₀
  have hGuardLo : 3*L ≤ (guard:ℝ) := by
    have h := (Nat.lt_floor_add_one (4*L)).le
    change 4*L ≤ (guard:ℝ)+1 at h
    linarith only [h,hL₂]
  have hGuardHi : (guard:ℝ) ≤ 4*L := Nat.floor_le (by positivity)
  have hRoom : 4*L ≤ N^(ω₁+εcut) := by
    change 4 ≤ N^(εcut-κ) at hWide
    have h := mul_le_mul_of_nonneg_right hWide hL₀
    rw [show L = N^(ω₁+κ) from rfl,← Real.rpow_add hN] at h
    convert h using 2 <;> ring
  have hD : C*N^ξ ≤ L := by
    change C ≤ N^(ω₁+κ-ξ) at hSmall
    have h := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN.le ξ)
    rwa [← Real.rpow_add hN,sub_add_cancel] at h
  refine ⟨hr,?_,?_,hInnerLo,hInnerHi,?_,hGuardLo,Nat.le_floor (hGuardHi.trans hRoom),hGuardHi,?_⟩
  · unfold r
    rw [Real.rpow_sub hN,Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hκ])) hN.le
  · have h : 0 < (inner:ℝ) := (half_pos (zero_lt_two.trans_le hL₂)).trans_le hInnerLo
    exact_mod_cast h
  · exact_mod_cast hInnerHi.trans ((by linarith only [hL₀] : L ≤ 3*L).trans hGuardLo)
  · unfold r
    rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hD hN.le

end LevyProbe
