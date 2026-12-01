module

public import Gaussian.ShortRangeNativeFarBandScales
public import Gaussian.ShortRangeNativeExteriorScale

/-! Choose the common native omission and exterior heights. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- On the original variable-clock window the same integer cutoff gives the
continuum exclusion length, the balanced omission height, and the exterior
row height. The constants and the reference exponent are fixed in advance. -/
theorem eventually_shortRange_native_omissionScales
    {δ τ ω₀ ωref ξ ωℓ ωA ωW σ κ c Cgap C A : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (href₀ : 0 ≤ ωref) (href : ωref < ω₀)
    (hξ : 0 ≤ ξ) (hξℓ : ξ < ωℓ) (hℓ : ωℓ < 1) (hξ₄ : ξ < 1/4)
    (hCore : 2*max ξ ωA < ω₀+1) (hWpow : 0 < ωW)
    (hσξ : σ ≤ ξ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c)
    (hGap : 1 ≤ Cgap) (hC : 8*Cgap ≤ C) (hA : C+1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ : ℝ, 0 < G → G ≤ 1 →
      let N := (n:ℝ)
      let Gf := min κ (c*κ/(48*Cgap))*G
      let W := N*c*κ*G/8
      let k := ⌊N^ωℓ⌋₊
      let R := A*N^ξ
      let L := N^ωℓ/(8*Cgap*N)
      let η := Real.sqrt (Gf/N)
      let h := (1/(Cgap*N))*(k:ℝ)/2
      let err := N^ξ/N
      let low := N^σ/N
      τ*N^(ω₀-1) ≤ t₀ → t₀ ≤ N^(-δ)*G^2 → N^ωW ≤ W →
      0 < Gf ∧ 2 ≤ W ∧ (N*Cgap)*(3*Gf) ≤ (⌊W⌋₊:ℝ) ∧
      err ≤ κ*G ∧ err+(C/N)*N^ωA ≤ Gf ∧
      0 ≤ t₀ ∧ N^ωref/N ≤ t₀ ∧ t₀ ≤ N^(-δ/2)*Gf^2 ∧
      0 < k ∧ k < n ∧ (k:ℝ) ≤ N^ωℓ ∧ 1 ≤ R ∧
      0 < L ∧ N^ωℓ/(C*N) ≤ L ∧ R/N ≤ L/2 ∧
      err+C/N ≤ R/N ∧ 2*L ≤ (k:ℝ)/(Cgap*N) ∧
      0 < η ∧ low ≤ η ∧ η ≤ Gf ∧ Gf ≤ 1 ∧ R ≤ N*η ∧
      0 < h ∧ h ≤ 1 ∧ low ≤ h ∧ R ≤ N*h ∧ 4*err ≤ (1/(Cgap*N))*(k:ℝ) ∧ N⁻¹ ≤ h := by
  have hGap₀ : 0 < Cgap := zero_lt_one.trans_le hGap
  have hC₁ : 1 ≤ C := by linarith only [hGap,hC]
  have hA₁ : 1 ≤ A := by linarith only [hC₁,hA]
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_shortRange_native_farBand_scales hδ hτ href hCore hWpow hκ hc hGap₀
      (zero_le_one.trans hC₁),
    eventually_shortRangeOmitted_native_cutoff_scales hξ hξℓ hℓ hξ₄ href₀
      (half_pos hδ).le hGap hA₁] with n hn hFar hCut G t₀ hG hG₁ N Gf W k R L η h err low
      hTime hTop hWide
  have hN₂ : (2:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  obtain ⟨hGf,hFraction,hW₂,hBeyond,hNear,hLower,hUpper⟩ := hFar G t₀ hG hTime hTop hWide
  have hGf₁ : Gf ≤ 1 := hFraction.trans
    ((mul_le_mul_of_nonneg_right hκ₁ hG.le).trans_eq (one_mul G) |>.trans hG₁)
  obtain ⟨hk,hkn,hkpow,hR,_,hL,hSmall,hCut,hη,hηerr,hηGf,_,hηsize⟩ :=
    hCut Gf hGf hGf₁ (by simpa only [neg_div] using hLower.trans hUpper)
  have hErr : err ≤ κ*G := by
    have hPositive : 0 ≤ (C/N)*N^ωA := by positivity
    have hLocal : err ≤ Gf := by linarith only [hNear,hPositive]
    exact hLocal.trans hFraction
  have hLow : low ≤ err := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁ hσξ) hN.le
  have hPow : 1 ≤ N^ξ := Real.one_le_rpow hN₁ hξ
  have hErrR : err+C/N ≤ R/N := by
    change N^ξ/N+C/N ≤ (A*N^ξ)/N
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hN.le
    have h₁ := mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hC₁)
    have h₂ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hN.le ξ)
    nlinarith only [h₁,h₂]
  have hErr₀ : err ≤ R/N := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ C/N)) hErrR
  have hLlower : N^ωℓ/(C*N) ≤ L := by
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _)
    · positivity
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hN.le
  have hkN : (k:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hkn.le
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hHeight := shortRange_nativeExterior_height_guards hN hk₀ hkN hGap hR hL hSmall
    hCut (hLow.trans hErr₀) hErr₀
  have ht₀ : 0 ≤ t₀ := (div_nonneg (Real.rpow_nonneg hN.le _) hN.le).trans hLower
  exact ⟨hGf,hW₂,hBeyond,hErr,hNear,ht₀,hLower,hUpper,hk,hkn,hkpow,hR,hL,hLlower,
    hSmall,hErrR,hCut,hη,hLow.trans hηerr,hηGf,hGf₁,hηsize,hHeight⟩

end LevyProbe
