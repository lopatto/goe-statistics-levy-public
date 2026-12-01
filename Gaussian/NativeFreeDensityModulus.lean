module

public import Gaussian.FreeDensityEnergySlope
public import Gaussian.NativeGaussianSlope

/-! The quantitative spatial modulus on the deterministic native bulk window. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- `universalityperturbation2`: under the original deterministic start
regularity and variance-time corridor, the free density has a bulk spatial
Lipschitz bound proportional to the inverse variance time. -/
theorem exists_eventually_freeDensity_native_energy_modulus {δ κ A : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ₁ : κ < 1) (hA : 1 < A) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill x i j = 0) →
      ∀ E E' : ℝ, E ∈ Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r) →
        E' ∈ Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r) →
        |freeDensity x s E'-freeDensity x s E| ≤ (C/s)*|E'-E| := by
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  let C := (b⁻¹+1)/Real.pi
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨n₀, hNative⟩ := eventually_diagonalCharacteristic_regular_native hδ hκ hκ₁ hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 n₀)] with n hn
  intro x E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hsLo hsHi hDiag E E' hE hE'
  have hn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
  have hnPos : 0 < n := (le_max_left 1 n₀).trans hn
  have h := hNative n hn₀ hnPos x E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hsLo hsHi hDiag
  have hHeight : 0 < 1-κ*r := by
    have hrκ : κ*r ≤ κ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ hκ.le
    linarith only [hrκ,hκ₁]
  have hL := abs_freeDensity_sub_le_of_characteristicSlope hnPos x hDiag h.1 hHeight hb
    (fun u hu η hη => (h.2.2 u η ⟨hu,hη.1,hη.1.le,hη.2⟩).2.2.2) hE hE'
  refine hL.trans_eq ?_
  dsimp only [C]
  ring

end LevyProbe
