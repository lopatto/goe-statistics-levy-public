module

public import Gaussian.LSYMixedInitialCutoffGeometry
public import Gaussian.ShortRangeNativeVarianceClock
public import Gaussian.ShortRangeOmittedScales
import Mathlib.Tactic.FieldSimp

/-! One fixed fraction of the original regularity radius suffices for the
native omitted-force estimate throughout the wide classical chart. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace LevyProbe

/-- The far classical anchors lie beyond three regularization radii while
every local rank lies within one radius. The original upper variance
bound leaves a strict power reserve even at this fixed fraction. -/
theorem eventually_shortRange_native_farBand_scales
    {δ τ ω₀ ωref ξ ωA ωW κ c Cgap C : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (href : ωref < ω₀)
    (hξ : 2*max ξ ωA < ω₀+1) (hWpow : 0 < ωW)
    (hκ : 0 < κ) (hc : 0 < c) (hGap : 0 < Cgap) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ : ℝ, 0 < G →
      let N := (n:ℝ)
      let f := min κ (c*κ/(48*Cgap))
      let Gf := f*G
      let W := N*c*κ*G/8
      let K := ⌊W⌋₊
      τ*N^(ω₀-1) ≤ t₀ → t₀ ≤ N^(-δ)*G^2 → N^ωW ≤ W →
      0 < Gf ∧ Gf ≤ κ*G ∧ 2 ≤ W ∧ (N*Cgap)*(3*Gf) ≤ (K:ℝ) ∧
      N^ξ/N+(C/N)*N^ωA ≤ Gf ∧
      N^ωref/N ≤ t₀ ∧ t₀ ≤ N^(-δ/2)*Gf^2 := by
  let f := min κ (c*κ/(48*Cgap))
  have hf : 0 < f := lt_min hκ (div_pos (mul_pos hc hκ) (by positivity))
  have hfκ : f ≤ κ := min_le_left _ _
  have hfWidth : f ≤ c*κ/(48*Cgap) := min_le_right _ _
  have hA : 0 ≤ C+1 := by linarith only [hC]
  have hRadius := eventually_lsy_mixed_fractional_radius hδ hτ hf hA hξ
  have hPrefactor := eventually_shortRange_native_variance_lower hτ href
  have hWidth := eventually_shortRangeConstant_le_nat_rpow 2 hWpow
  have hExponent : 0 < δ/2 := half_pos hδ
  have hSmall := eventually_shortRangeConstant_le_nat_rpow (f^2)⁻¹ hExponent
  filter_upwards [eventually_ge_atTop (1:ℕ),hRadius,hPrefactor,hWidth,hSmall] with
    n hn hRadius hPrefactor hWidth hSmall G t₀ hG N f' Gf W K hTime hUpper hW
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (zero_lt_one.trans_le hn)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hGf : 0 < Gf := mul_pos hf hG
  have hGfκ : Gf ≤ κ*G := mul_le_mul_of_nonneg_right hfκ hG.le
  have hW₂ : 2 ≤ W := hWidth.trans hW
  have hFloor : W/2 ≤ (K:ℝ) := half_le_natFloor_of_two_le hW₂
  have hCoeff : (48*Cgap)*f ≤ c*κ := by
    simpa only [mul_comm (48*Cgap) f] using (le_div_iff₀ (by positivity : 0 < 48*Cgap)).mp hfWidth
  have hFar : (N*Cgap)*(3*Gf) ≤ (K:ℝ) := by
    apply (show (N*Cgap)*(3*Gf) ≤ W/2 from ?_).trans hFloor
    change (N*Cgap)*(3*(f*G)) ≤ (N*c*κ*G/8)/2
    have h := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hN.le hG.le)
    nlinarith only [h]
  have hErr : N^ξ/N+(C/N)*N^ωA ≤ Gf := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hN₁ (le_max_left ξ ωA)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hN₁ (le_max_right ξ ωA)
    calc
      _ ≤ N^(max ξ ωA)/N+(C/N)*N^(max ξ ωA) :=
        add_le_add (div_le_div_of_nonneg_right h₁ hN.le)
          (mul_le_mul_of_nonneg_left h₂ (div_nonneg hC hN.le))
      _ = (C+1)*N^(max ξ ωA-1) := by rw [Real.rpow_sub hN,Real.rpow_one]; ring
      _ ≤ _ := (hRadius G t₀ hG hTime hUpper).2
  have hSmall' : N^(-δ/2) ≤ f^2 := by
    rw [neg_div,Real.rpow_neg hN.le]
    have h := inv_le_inv₀ (Real.rpow_pos_of_pos hN (δ/2)) (inv_pos.mpr (sq_pos_of_pos hf))
    simpa only [inv_inv] using h.mpr hSmall
  have hUpper' : t₀ ≤ N^(-δ/2)*Gf^2 := calc
    _ ≤ N^(-δ)*G^2 := hUpper
    _ = (N^(-δ/2)*N^(-δ/2))*G^2 := by
      rw [← Real.rpow_add hN,show -δ/2 + -δ/2 = -δ by ring]
    _ ≤ (N^(-δ/2)*f^2)*G^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSmall' (Real.rpow_nonneg hN.le _)) (sq_nonneg G)
    _ = _ := by change (N^(-δ/2)*f^2)*G^2 = N^(-δ/2)*(f*G)^2; ring
  exact ⟨hGf,hGfκ,hW₂,hFar,hErr,hPrefactor.trans hTime,hUpper'⟩

end LevyProbe
