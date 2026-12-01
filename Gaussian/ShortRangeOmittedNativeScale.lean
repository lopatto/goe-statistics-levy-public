module

public import Gaussian.ShortRangeOmittedScales
public import Gaussian.ShortRangeDuhamelPowerScales

/-! Select the real regularization scales for the integer native cutoff.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- Lemma 3.8 uses the rounded original particle cutoff. Its half-width
allows both the rigidity error and the empirical-to-classical shift. The
balanced imaginary height lies in the original local-law rectangle. -/
theorem eventually_shortRangeOmitted_native_cutoff_scales {ξ ωℓ ω₀ σ C A : ℝ}
    (hξ : 0 ≤ ξ) (hξℓ : ξ < ωℓ) (hℓ : ωℓ < 1) (hξ₄ : ξ < 1/4)
    (hω₀ : 0 ≤ ω₀) (hσ : 0 ≤ σ) (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ, 0 < G → G ≤ 1 →
      let N := (n:ℝ)
      let k := ⌊N^ωℓ⌋₊
      let R := A*N^ξ
      let L := N^ωℓ/(8*C*N)
      let η := Real.sqrt (G/N)
      N^ω₀/N ≤ N^(-σ)*G^2 →
      0 < k ∧ k < n ∧ (k:ℝ) ≤ N^ωℓ ∧ 1 ≤ R ∧ N^ξ ≤ R ∧
        0 < L ∧ R/N ≤ L/2 ∧ 2*L ≤ (k:ℝ)/(C*N) ∧
        0 < η ∧ N^ξ/N ≤ η ∧ η ≤ G ∧ η ≤ 1 ∧ R ≤ N*η := by
  have hℓ₀ : 0 < ωℓ := hξ.trans_lt hξℓ
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_shortRangeConstant_le_nat_rpow 2 hℓ₀,
    eventually_shortRangeConstant_le_nat_rpow (16*C*A) (sub_pos.mpr hξℓ),
    eventually_shortRangeConstant_le_nat_rpow A (sub_pos.mpr hξ₄)] with
    n hn hFloor hMargin hHeight G hG hG₁ N k R L η hSmooth
  have hN₂ : (2:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 < N := (by norm_num : (1:ℝ) < 2).trans_le hN₂
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hCut := half_le_natFloor_of_two_le hFloor
  change N^ωℓ/2 ≤ (k:ℝ) at hCut
  have hkUpper : (k:ℝ) ≤ N^ωℓ := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hkPos : 0 < (k:ℝ) := (half_pos (Real.rpow_pos_of_pos hN _)).trans_le hCut
  have hkn : (k:ℝ) < N := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hN₁ hℓ
    rw [Real.rpow_one] at h
    exact hkUpper.trans_lt h
  have hRlower : N^ξ ≤ R := by
    have h := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hN.le ξ)
    simpa only [one_mul,R] using h
  have hR₁ : 1 ≤ R := (Real.one_le_rpow hN₁.le hξ).trans hRlower
  have hL : 0 < L := by dsimp only [L]; positivity
  have hMargin' : (16*C*A)*N^ξ ≤ N^ωℓ := by
    change 16*C*A ≤ N^(ωℓ-ξ) at hMargin
    have h := mul_le_mul_of_nonneg_right hMargin (Real.rpow_nonneg hN.le ξ)
    rwa [← Real.rpow_add hN,sub_add_cancel] at h
  have hSmall : R/N ≤ L/2 := by
    dsimp only [R,L]
    rw [div_div]
    apply (div_le_div_iff₀ hN (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hMargin' hN.le
    nlinarith only [h]
  have hLower : 2*L ≤ (k:ℝ)/(C*N) := by
    dsimp only [L]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (mul_pos hC₀ hN)).2
    have h := mul_le_mul_of_nonneg_right hCut (show 0 ≤ 8*C*N by positivity)
    have hP := Real.rpow_nonneg hN.le ωℓ
    have hNonneg := mul_nonneg hP (mul_nonneg hC₀.le hN.le)
    nlinarith only [h,hNonneg]
  obtain ⟨hη,hηG,hηLow,hηScale,_,_⟩ :=
    shortRange_balanced_height_scales hN₁.le hG hω₀ hσ (δ:=1/4) le_rfl hSmooth
  have hηLower : N^ξ/N ≤ η :=
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁.le hξ₄.le) hN.le).trans hηLow
  have hRH : R ≤ N*η := by
    change A ≤ N^(1/4-ξ) at hHeight
    have h := mul_le_mul_of_nonneg_right hHeight (Real.rpow_nonneg hN.le ξ)
    rw [← Real.rpow_add hN,sub_add_cancel] at h
    apply h.trans
    change N^(1/4)/N ≤ η at hηLow
    simpa only [mul_comm η N] using (div_le_iff₀ hN).mp hηLow
  refine ⟨by exact_mod_cast hkPos,?_,hkUpper,hR₁,hRlower,hL,hSmall,hLower,hη,hηLower,hηG,
    hηG.trans hG₁,hRH⟩
  dsimp only [N] at hkn
  exact_mod_cast hkn

end LevyProbe
