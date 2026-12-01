module

public import Gaussian.FreeCDFTimeModulus
public import Gaussian.NativeFreeDensityBounds
import Gaussian.WeakDiagonalCorridor

/-! Native bulk CDF increments on a deterministic variance-time interval. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: the cumulative mass at a native bulk
energy changes by at most the elapsed variance time times `C log N`. -/
theorem exists_eventually_integral_Iic_freeDensity_time_sub_le {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (E₀ r η₀ s t : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ t → t ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill x i j = 0) →
      ∀ E ∈ Icc (E₀-r/2) (E₀+r/2),
        |(∫ u in Iic E, freeDensity x t u)-(∫ u in Iic E, freeDensity x s u)| ≤
          C*Real.log n*(t-s) := by
  let H := 1/(16*A^2)
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hH : 0 < H := by dsimp only [H]; positivity
  obtain ⟨C, hC, hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  obtain ⟨n₀, hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨C*A/Real.pi, by positivity, ?_⟩
  filter_upwards [hFree, eventually_ge_atTop (max 1 n₀)] with n hFree_n hn
  intro x E₀ r η₀ s t hr hr₁ hη₀ hScale hReg hsLo hst htHi hDiag E hE
  have hn₁ : 1 ≤ n := (le_max_left 1 n₀).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
  have hnPos : 0 < n := hn₁
  let _ : Nonempty (Fin n) := ⟨⟨0, hnPos⟩⟩
  have hBounds (u : ℝ) (hu : u ∈ Icc s t) :=
    hCorr n hn₀ hnPos x E₀ r η₀ u hr hr₁ hη₀ hScale hReg (hsLo.trans hu.1) (hu.2.trans htHi) hDiag
  have hs : 0 < s := (hBounds s (left_mem_Icc.mpr hst)).1
  have ht : 0 < t := hs.trans_le hst
  have hM : 0 ≤ C*Real.log n := mul_nonneg hC.le (Real.log_nonneg (Nat.one_le_cast.mpr hn₁))
  have hFlux (u : ℝ) (hu : u ∈ Icc s t) (η : ℝ) (hη : η ∈ Ioc 0 H) :
      let m := timeFreeStieltjes (eigenvalue x) (fun _ => (E : ℂ)+(η : ℂ)*Complex.I) u
      ‖m‖ ≤ C*Real.log n ∧ m.im ≤ A := by
    have huPos : 0 < u := hs.trans_le hu.1
    have hEq : timeFreeStieltjes (eigenvalue x) (fun _ => (E : ℂ)+(η : ℂ)*Complex.I) u =
        freeStieltjes x u E η := by
      unfold timeFreeStieltjes timeFreeCharacteristic
      rw [dite_eq_left huPos]
      exact stieltjesVector_freeBranchPoint_eq_freeStieltjes hnPos x huPos hη.1
    dsimp only
    rw [hEq]
    refine ⟨?_, ((hBounds u hu).2.2 E η ⟨hE,hη.1,hη.1.le,hη.2⟩).2.1⟩
    exact (hFree_n x E₀ r η₀ u hr hr₁ hη₀ hScale hReg (hsLo.trans hu.1)
      (hu.2.trans htHi) hDiag E hE).2.2 η hη
  have hComparison := abs_freeBranchCDF_time_sub_le_of_stieltjes_bounds (eigenvalue x)
    (E := E) (B := A) hs hst hH hM hFlux
  rw [← freeBranchCDF_eq_integral_Iic_freeDensity hnPos x ht E,
    ← freeBranchCDF_eq_integral_Iic_freeDensity hnPos x hs E]
  exact hComparison.trans_eq (by ring)

end LevyProbe
