module

public import Gaussian.InterpolationReferenceMeasure
public import Gaussian.ScalarMeasureSubordination
public import Gaussian.SpectralMeasureComplexLipschitz

/-! Transfer of the initial particle matching to the two physical free transforms. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- With (tB) small, the initial reference error transfers to the
evolved physical transforms at the same microscopic Stieltjes scale. -/
theorem norm_interpolationReference_physicalStieltjes_sub_le
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (particles : Fin n → ℝ)
    {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |particles i-path i| ≤ b)
    {z m : ℂ} (hz : 0 < z.im) (hbz : b+L ≤ z.im/2)
    {t B U : ℝ} (ht : 0 ≤ t) (hSmall : t*B ≤ 1/2) (hm : 0 ≤ m.im)
    (hM : stieltjesVector particles (z+(t : ℂ)*m) = m) :
    let μ := interpolationReferenceMeasure p lo hi path particles
    let u := freeSpectralMeasureStieltjes μ t z
    let w₀ := z+(t : ℂ)*u
    let w₁ := z+(t : ℂ)*m
    (∀ r ∈ Icc (0 : ℝ) 1,
      ‖∫ x, (spectralCauchyKernel (w₀+(r : ℂ)*(w₁-w₀)) x)^2 ∂μ‖ ≤ B) →
    (spectralMeasureStieltjes μ w₁).im ≤ U →
    ‖m-u‖ ≤ 4*(b+L)*U/z.im := by
  intro μ u w₀ w₁ hB hU
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath particles
  have hUsol : 0 < u.im ∧ spectralMeasureStieltjes μ w₀ = u :=
    freeSpectralMeasureStieltjes_spec μ ht hz
  have hw₀ : 0 < w₀.im := by
    change 0 < (z+(t : ℂ)*u).im
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hz (mul_nonneg ht hUsol.1.le)
  have hw₁ge : z.im ≤ w₁.im := by
    change z.im ≤ (z+(t : ℂ)*m).im
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht hm)
  have hw₁ := hz.trans_le hw₁ge
  have hb₁ : b+L ≤ w₁.im/2 := hbz.trans (div_le_div_of_nonneg_right hw₁ge (by norm_num))
  have hD := norm_stieltjesVector_sub_interpolationReference_le hp₀ hp₁ h hPath particles
    hL hLip hb hRanks hw₁ hb₁
  change ‖stieltjesVector particles w₁-spectralMeasureStieltjes μ w₁‖ ≤
    (2*(b+L)/w₁.im)*(spectralMeasureStieltjes μ w₁).im at hD
  change stieltjesVector particles w₁ = m at hM
  rw [hM] at hD
  have hUt : 0 ≤ U := (spectralMeasureStieltjes_im_pos μ hw₁).le.trans hU
  have hD' : ‖m-spectralMeasureStieltjes μ w₁‖ ≤ (2*(b+L)/z.im)*U := by
    refine hD.trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hz hw₁ge)
      hU (spectralMeasureStieltjes_im_pos μ hw₁).le (by positivity)
  have hW : w₁-w₀ = (t : ℂ)*(m-u) := by unfold w₀ w₁; ring
  have hComp := norm_spectralMeasureStieltjes_sub_le_of_segment_bound μ hw₁ hw₀ B hB
  rw [hUsol.2,hW,norm_mul,Complex.norm_of_nonneg ht] at hComp
  have hh : m-u = (m-spectralMeasureStieltjes μ w₁)+(spectralMeasureStieltjes μ w₁-u) := by ring
  have hNorm := norm_add_le (m-spectralMeasureStieltjes μ w₁) (spectralMeasureStieltjes μ w₁-u)
  have hTri := hNorm.trans (add_le_add hD' hComp)
  rw [← hh,← mul_assoc] at hTri
  have hAbsorb := mul_le_mul_of_nonneg_right hSmall (norm_nonneg (m-u))
  have hResult : ‖m-u‖ ≤ 2*((2*(b+L)/z.im)*U) := by linarith only [hTri,hAbsorb]
  exact hResult.trans_eq (by ring)

end LevyProbe
