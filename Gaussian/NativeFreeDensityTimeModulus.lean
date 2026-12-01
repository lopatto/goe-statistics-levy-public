module

public import Gaussian.FreeDensityTimeSlope
public import Gaussian.NativeFreeDensityBounds
import Gaussian.WeakDiagonalCorridor

/-! Native bulk time modulus of the actual scalar density. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- `universalityperturbation2`: the free density at a fixed native bulk
energy changes by at most `C log N` times the relative variance-time increment. -/
theorem exists_eventually_abs_freeDensity_time_sub_le {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (E₀ r η₀ s t : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ t → t ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill x i j = 0) →
      ∀ E ∈ Icc (E₀-r/2) (E₀+r/2),
        |freeDensity x t E-freeDensity x s E| ≤ C*Real.log n*((t-s)/s) := by
  let H := 1/(16*A^2)
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hH : 0 < H := by dsimp only [H]; positivity
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  obtain ⟨C, hC, hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  obtain ⟨n₀, hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨C/(b*Real.pi), by positivity, ?_⟩
  filter_upwards [hFree, eventually_ge_atTop (max 1 n₀)] with n hFree_n hn
  intro x E₀ r η₀ s t hr hr₁ hη₀ hScale hReg hsLo hst htHi hDiag E hE
  have hn₁ : 1 ≤ n := (le_max_left 1 n₀).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
  have hnPos : 0 < n := hn₁
  have hBounds (u : ℝ) (hu : u ∈ Icc s t) :=
    hCorr n hn₀ hnPos x E₀ r η₀ u hr hr₁ hη₀ hScale hReg (hsLo.trans hu.1) (hu.2.trans htHi) hDiag
  have hs : 0 < s := (hBounds s (left_mem_Icc.mpr hst)).1
  have hM : 0 ≤ C*Real.log n := mul_nonneg hC.le (Real.log_nonneg (Nat.one_le_cast.mpr hn₁))
  have hDom (u : ℝ) (hu : u ∈ Icc s t) (η : ℝ) (hη : η ∈ Ioc 0 H) :
      ‖freeStieltjes x u E η‖ ≤ C*Real.log n ∧
        b ≤ (characteristicSlope (fun i => symmetricFill x i i) u (subordinatePoint x u E η)).re := by
    exact ⟨(hFree_n x E₀ r η₀ u hr hr₁ hη₀ hScale hReg (hsLo.trans hu.1) (hu.2.trans htHi)
      hDiag E hE).2.2 η hη, ((hBounds u hu).2.2 E η ⟨hE,hη.1,hη.1.le,hη.2⟩).2.2.2⟩
  exact (abs_freeDensity_time_sub_le_of_characteristicSlope hnPos x hDiag hs hst hH hb hM hDom).trans_eq
    (by ring)

end LevyProbe
