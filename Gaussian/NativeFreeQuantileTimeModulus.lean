module

public import Gaussian.NativeFreeCDFTimeModulus

/-! Converting a native cumulative mass increment to motion of a fixed bulk rank. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The two positions with the same cumulative rank move by at most the
change in that cumulative mass at the first position, divided by the lower
bound on the final density along the segment. -/
theorem abs_free_quantile_time_sub_le_of_density_floor {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s t u v c M : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hFloor : ∀ z ∈ uIcc u v, c ≤ freeDensity x t z)
    (hRank : (∫ z in Iic v, freeDensity x t z) = (∫ z in Iic u, freeDensity x s z))
    (hMass : |(∫ z in Iic u, freeDensity x t z)-(∫ z in Iic u, freeDensity x s z)| ≤ M) :
    |v-u| ≤ M/c := by
  let F (z : ℝ) := ∫ w in Iic z, freeDensity x t w
  have hMonoFloor {a b : ℝ} (hab : a ≤ b) (hF : ∀ z ∈ Icc a b, c ≤ freeDensity x t z) :
      c*(b-a) ≤ F b-F a := by
    have h := mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn x ht hab hF
    rw [freeBranchCDF_eq_integral_Iic_freeDensity hn x ht b,
      freeBranchCDF_eq_integral_Iic_freeDensity hn x ht a] at h
    exact h
  have hStep : c*|v-u| ≤ |F v-F u| := by
    rcases le_or_gt u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      exact (hMonoFloor huv (by simpa only [uIcc_of_le huv] using hFloor)).trans (le_abs_self _)
    · rw [abs_sub_comm v u, abs_sub_comm (F v) (F u), abs_of_nonneg (sub_nonneg.mpr hvu.le)]
      exact (hMonoFloor hvu.le (by simpa only [uIcc_comm u v, uIcc_of_le hvu.le] using hFloor)).trans
        (le_abs_self _)
  have hEq : F v = ∫ z in Iic u, freeDensity x s z := hRank
  have hCompare : |F v-F u| ≤ M := by
    rw [abs_sub_comm, hEq]
    exact hMass
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hStep.trans hCompare)

/-- `universalityperturbation2`: same-rank locations in the native bulk
window move by at most the elapsed variance time times `C log N`. -/
theorem exists_eventually_abs_free_quantile_time_sub_le {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (E₀ r η₀ s t : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ t → t ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill x i j = 0) →
      ∀ u v : ℝ, u ∈ Icc (E₀-r/2) (E₀+r/2) → v ∈ Icc (E₀-r/2) (E₀+r/2) →
        (∫ z in Iic v, freeDensity x t z) = (∫ z in Iic u, freeDensity x s z) →
        |v-u| ≤ C*Real.log n*(t-s) := by
  let c := (1/A)/Real.pi
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨C,hC,hModulus⟩ := exists_eventually_integral_Iic_freeDensity_time_sub_le hδ hA
  obtain ⟨_,_,hNative⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  refine ⟨C/c, div_pos hC hc, ?_⟩
  filter_upwards [hModulus, hNative, eventually_ge_atTop (1 : ℕ)] with n hMod hFree hn
  intro x E₀ r η₀ s t hr hr₁ hη hScale hReg hsLo hst htHi hDiag u v hu hv hRank
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hηPos := (Real.rpow_pos_of_pos hn' (δ-1)).trans_le hη
  have ht := (mul_pos (Real.rpow_pos_of_pos hn' δ) hηPos).trans_le (hsLo.trans hst)
  have hFloor (z : ℝ) (hz : z ∈ uIcc u v) : c ≤ freeDensity x t z :=
    (hFree x E₀ r η₀ t hr hr₁ hη hScale hReg (hsLo.trans hst) htHi hDiag z
      (uIcc_subset_Icc hu hv hz)).1
  have hMass := hMod x E₀ r η₀ s t hr hr₁ hη hScale hReg hsLo hst htHi hDiag u hu
  exact (abs_free_quantile_time_sub_le_of_density_floor hn x ht hc hFloor hRank hMass).trans_eq (by ring)

end LevyProbe
