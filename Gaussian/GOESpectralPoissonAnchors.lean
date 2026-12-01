module

public import Gaussian.GOEEmpiricalSpectralMeasure
public import Gaussian.SpectralCDFPoissonComparison
public import Gaussian.SemicircleSpectralMeasure
public import Gaussian.SpectralVectorContinuity

/-! The actual ascending GOE spectrum has uniform broad Poisson anchors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The spectral-measure transform is exactly the finite transform of the
ascending GOE eigenvalues, including arbitrary multiplicities. -/
theorem spectralMeasureStieltjes_empirical_eq_ascending {n : ℕ}
    (M : UpperEntries n) (z : ℂ) :
    spectralMeasureStieltjes (empiricalSpectralMeasure M) z = stieltjesVector (ascendingGOEEigenvalue M) z := by
  rw [stieltjesVector_ascendingGOEEigenvalue_eq_eigenvalue]
  rw [spectralMeasureStieltjes,integral_empiricalSpectralMeasure,stieltjesVector,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

/-- A uniform real CDF comparison transfers the semicircle Poisson bound
without losing anything beyond the exact 1/η smoothing scale. -/
theorem abs_im_stieltjesVector_ascending_sub_semicircle_le {n : ℕ}
    (hn : 0 < n) (M : UpperEntries n) {δ : ℝ}
    (hC : ∀ E : ℝ, let F := ∫ x in Iio E, semicircleDensity x
      |(empiricalSpectralMeasure M).real (Iio E)-F| ≤ δ ∧
      |(empiricalSpectralMeasure M).real (Iic E)-F| ≤ δ)
    {z : ℂ} (hz : 0 < z.im) :
    |(stieltjesVector (ascendingGOEEigenvalue M) z).im-
      (spectralMeasureStieltjes semicircleSpectralMeasure z).im| ≤ 2*δ/z.im := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hOpen (E : ℝ) : |(empiricalSpectralMeasure M).real (Iio E)-
      semicircleSpectralMeasure.real (Iio E)| ≤ δ := by
    rw [semicircleSpectralMeasure_real_apply measurableSet_Iio]
    exact (hC E).1
  have hClosed (E : ℝ) : |(empiricalSpectralMeasure M).real (Iic E)-
      semicircleSpectralMeasure.real (Iic E)| ≤ δ := by
    rw [semicircleSpectralMeasure_real_apply measurableSet_Iic,integral_Iic_eq_integral_Iio]
    exact (hC E).2
  rw [← spectralMeasureStieltjes_empirical_eq_ascending]
  exact abs_im_spectralMeasureStieltjes_sub_le_of_CDF (empiricalSpectralMeasure M)
    semicircleSpectralMeasure hClosed hOpen hz

/-- With arbitrary polynomial exceptional probability the actual
GOE transform is uniformly bounded above at all energies for η≥N^(σ-1). -/
theorem eventually_exists_goe_broadPoisson_upper {σ : ℝ} (hσ : 0 < σ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Set (UpperEntries n), MeasurableSet B ∧
      (goe n).real Bᶜ ≤ (n : ℝ)^(-D) ∧
      ∀ M ∈ B, ∀ (z : ℂ), (n : ℝ)^(σ-1) ≤ z.im →
        (stieltjesVector (ascendingGOEEigenvalue M) z).im ≤ 3 := by
  filter_upwards [eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le hσ D,
    eventually_gt_atTop (0 : ℕ)] with n hB hn
  obtain ⟨B,hBM,hP,hCDF⟩ := hB
  refine ⟨B,hBM,hP,fun M hM z hz => ?_⟩
  have hRate : 0 < (n : ℝ)^(σ-1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hz₀ := hRate.trans_le hz
  have hDelta := abs_im_stieltjesVector_ascending_sub_semicircle_le hn M (hCDF M hM) hz₀
  have hB : 2*(n : ℝ)^(σ-1)/z.im ≤ 2 := (div_le_iff₀ hz₀).mpr
    (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hs := im_spectralMeasureStieltjes_semicircleSpectralMeasure_le_one hz₀
  linarith only [le_abs_self ((stieltjesVector (ascendingGOEEigenvalue M) z).im-
    (spectralMeasureStieltjes semicircleSpectralMeasure z).im),hDelta,hB,hs]

end LevyProbe
