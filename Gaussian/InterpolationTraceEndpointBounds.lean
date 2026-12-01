module

public import Gaussian.InterpolationSubordinationComparison
public import Gaussian.SpectralMeasureUniformStability

/-! The mixed reference trace comparison at time zero and fixed positive heights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- At time zero the exact matching-cell comparison is already the local law. -/
theorem norm_initialInterpolationTrace_sub_freeReference_le
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (v : Fin n → ℝ) {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |v i-path i| ≤ b)
    {z : ℂ} (hz : 0 < z.im) (hWidth : b+L ≤ z.im/2) :
    let μ := interpolationReferenceMeasure p lo hi path v
    ‖stieltjesVector v z-freeSpectralMeasureStieltjes μ 0 z‖ ≤
      (2*(b+L)/z.im)*(spectralMeasureStieltjes μ z).im := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath v
  rw [freeSpectralMeasureStieltjes_zero μ hz]
  exact norm_stieltjesVector_sub_interpolationReference_le hp₀ hp₁ h hPath v
    hL hLip hb hRanks hz hWidth

/-- For large spectral height the universal Ward bound is enough for the
mixed/finite deterministic comparison, without a bulk lower density. -/
theorem norm_interpolationReference_physicalStieltjes_sub_le_large_height
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (v : Fin n → ℝ) {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |v i-path i| ≤ b)
    {z m : ℂ} (hz : 0 < z.im) (hWidth : b+L ≤ z.im/2)
    {s : ℝ} (hs : 0 ≤ s) (hTime : s ≤ z.im^2/2) (hm : 0 ≤ m.im)
    (hFix : stieltjesVector v (z+(s : ℂ)*m) = m) :
    let μ := interpolationReferenceMeasure p lo hi path v
    ‖m-freeSpectralMeasureStieltjes μ s z‖ ≤ 4*(b+L)/z.im^2 := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath v
  let m₀ := freeSpectralMeasureStieltjes μ s z
  let w₀ := z+(s : ℂ)*m₀
  let w₁ := z+(s : ℂ)*m
  have hW₀ : z.im ≤ w₀.im := by
    simp only [w₀,Complex.add_im,Complex.im_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg hs (freeSpectralMeasureStieltjes_spec μ hs hz).1.le)
  have hW₁ : z.im ≤ w₁.im := by
    simp only [w₁,Complex.add_im,Complex.im_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg hs hm)
  have hSmall : s*(z.im⁻¹)^2 ≤ 1/2 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_iff₀ (sq_pos_of_pos hz)).mpr (hTime.trans_eq (by ring))
  have hB (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖∫ x, (spectralCauchyKernel (w₀+(r : ℂ)*(w₁-w₀)) x)^2 ∂μ‖ ≤ z.im⁻¹^2 := by
    let w' := w₀+(r : ℂ)*(w₁-w₀)
    have hIm : w'.im = (1-r)*w₀.im+r*w₁.im := by
      simp only [w',Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im]
      ring
    have hw : z.im ≤ w'.im := by
      rw [hIm]
      have hL₀ := mul_le_mul_of_nonneg_left hW₀ (sub_nonneg.mpr hr.2)
      have hL₁ := mul_le_mul_of_nonneg_left hW₁ hr.1
      linarith only [hL₀,hL₁]
    exact (norm_integral_spectralCauchyKernel_sq_le_inv_height_sq μ (hz.trans_le hw)).trans
      (pow_le_pow_left₀ (inv_nonneg.mpr (hz.trans_le hw).le) (inv_anti₀ hz hw) 2)
  have hU : (spectralMeasureStieltjes μ w₁).im ≤ z.im⁻¹ :=
    (Complex.im_le_norm _).trans ((norm_spectralMeasureStieltjes_le_inv_height μ (hz.trans_le hW₁)).trans
      (inv_anti₀ hz hW₁))
  have hB := norm_interpolationReference_physicalStieltjes_sub_le hp₀ hp₁ h hPath v
    hL hLip hb hRanks hz hWidth hs hSmall hm hFix hB hU
  exact hB.trans_eq (by ring)

end LevyProbe
