module

public import Gaussian.DysonPaddedReferencePhysical

/-! Uniform physical Stieltjes error from the distant ghost atoms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- A power of the ghost resolvent gains the same power of the real
separation from the spectral window, uniformly in the height. -/
theorem norm_dysonPaddedGhostPhysicalPolePower_le (k : ℕ) {n : ℕ} (center : Fin (n+1))
    (x : Fin (n+1) → ℝ) {outer gap K : ℝ}
    (hOuter : K < outer) (hGap : 0 ≤ gap) (z : ℂ) (hZ : |z.re| ≤ K) :
    ‖(((n+1:ℕ):ℂ))⁻¹*∑ j : Fin n,
      (spectralCauchyKernel z (dysonPaddedStart center outer gap x (dysonPaddedGhostRank center j)))^k‖ ≤
      ((n:ℝ)/((n+1:ℕ):ℝ))*((outer-K)⁻¹)^k := by
  let δ := outer-K
  let g (j : Fin n) := dysonPaddedStart center outer gap x (dysonPaddedGhostRank center j)
  have hδ : 0 < δ := sub_pos.2 hOuter
  have hFar (j : Fin n) : δ ≤ ‖(g j:ℂ)-z‖ := calc
    _ ≤ |g j|-|z.re| :=
      sub_le_sub (abs_dysonPaddedStart_ghost_ge center ((abs_nonneg _).trans (hZ.trans hOuter.le)) hGap x j) hZ
    _ ≤ |g j-z.re| := abs_sub_abs_le_abs_sub _ _
    _ ≤ _ := by simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((g j:ℂ)-z)
  have hTerm (j : Fin n) : ‖spectralCauchyKernel z (g j)‖ ≤ δ⁻¹ := by
    unfold spectralCauchyKernel
    rw [norm_inv]
    exact inv_anti₀ hδ (hFar j)
  change ‖(((n+1:ℕ):ℂ))⁻¹*∑ j : Fin n, (spectralCauchyKernel z (g j))^k‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (((n+1:ℕ):ℝ))⁻¹*∑ j : Fin n, ‖(spectralCauchyKernel z (g j))^k‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (((n+1:ℕ):ℝ))⁻¹*∑ _j : Fin n, (δ⁻¹)^k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hTerm j) k) (by positivity)
    _ = _ := by simp [δ,nsmul_eq_mul,div_eq_mul_inv]; ring

/-- At any physical spectral height, the distant atoms contribute at most
their native weight divided by the real separation from the chosen window. -/
theorem norm_dysonPaddedGhostPhysicalCorrection_le {n : ℕ} (center : Fin (n+1))
    (x : Fin (n+1) → ℝ) {outer gap K : ℝ}
    (hOuter : K < outer) (hGap : 0 ≤ gap) (z : ℂ) (hZ : |z.re| ≤ K) :
    ‖(((n+1:ℕ):ℂ))⁻¹*∑ j : Fin n,
      spectralCauchyKernel z (dysonPaddedStart center outer gap x (dysonPaddedGhostRank center j))‖ ≤
      ((n:ℝ)/((n+1:ℕ):ℝ))*(outer-K)⁻¹ := by
  simpa only [pow_one] using norm_dysonPaddedGhostPhysicalPolePower_le 1 center x hOuter hGap z hZ

end LevyProbe
