module

public import Gaussian.NativeFreeDensityModulus
public import Gaussian.NativeFreeDensityTimeModulus
public import Gaussian.NativeFreeQuantileTimeModulus

/-! Comparing the initial matched bulk density with the final unfolding density. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: the density used to match the initial
labels and the density used to unfold the final fixed energy differ only
by the energy-cell error and the relative variance-time error. -/
theorem exists_eventually_abs_matched_freeDensity_sub_le {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (E₀ r η₀ s t : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ t → t ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill x i j = 0) →
      ∀ b v E d : ℝ, b ∈ Icc (E₀-r/2) (E₀+r/2) → v ∈ Icc (E₀-r/2) (E₀+r/2) →
        E ∈ Icc (E₀-r/2) (E₀+r/2) → |E-v| ≤ d →
        (∫ z in Iic v, freeDensity x t z) = (∫ z in Iic b, freeDensity x s z) →
        |freeDensity x t E-freeDensity x s b| ≤ (C₁*d+C₂*Real.log n*(t-s))/s := by
  obtain ⟨CS,hCS,hSpace⟩ := exists_eventually_freeDensity_native_energy_modulus
    hδ (show 0 < (1/2 : ℝ) by norm_num) (by norm_num) hA
  obtain ⟨CT,hCT,hTime⟩ := exists_eventually_abs_freeDensity_time_sub_le hδ hA
  obtain ⟨CQ,hCQ,hQuantile⟩ := exists_eventually_abs_free_quantile_time_sub_le hδ hA
  refine ⟨CS,CT+CS*CQ,hCS,by positivity,?_⟩
  filter_upwards [hSpace,hTime,hQuantile,eventually_ge_atTop (1 : ℕ)] with n hS hT hQ hn
  intro x E₀ r η₀ s t hr hr₁ hη hScale hReg hsLo hst htHi hDiag b v E d hb hv hE hNear hRank
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hηPos := (Real.rpow_pos_of_pos hnPos (δ-1)).trans_le hη
  have hs := (mul_pos (Real.rpow_pos_of_pos hnPos δ) hηPos).trans_le hsLo
  have hGeometry : |E-b| ≤ d+CQ*Real.log n*(t-s) := by
    rw [show E-b = (E-v)+(v-b) by ring]
    exact (abs_add_le _ _).trans (add_le_add hNear
      (hQ x E₀ r η₀ s t hr hr₁ hη hScale hReg hsLo hst htHi hDiag b v hb hv hRank))
  have hSpaceRate : |freeDensity x s E-freeDensity x s b| ≤ (CS/s)*|E-b| := by
    have h := hS x E₀ r η₀ s hr hr₁ hη hScale hReg hsLo (hst.trans htHi) hDiag b E
    have hRad : (1-(1/2 : ℝ))*r = r/2 := by ring
    rw [hRad] at h
    exact h hb hE
  have hTimeRate := hT x E₀ r η₀ s t hr hr₁ hη hScale hReg hsLo hst htHi hDiag E hE
  calc
    _ ≤ |freeDensity x t E-freeDensity x s E|+|freeDensity x s E-freeDensity x s b| := by
      rw [show freeDensity x t E-freeDensity x s b =
        (freeDensity x t E-freeDensity x s E)+(freeDensity x s E-freeDensity x s b) by ring]
      exact abs_add_le _ _
    _ ≤ CT*Real.log n*((t-s)/s)+(CS/s)*(d+CQ*Real.log n*(t-s)) :=
      add_le_add hTimeRate (hSpaceRate.trans (mul_le_mul_of_nonneg_left hGeometry (div_nonneg hCS.le hs.le)))
    _ = _ := by ring

end LevyProbe
