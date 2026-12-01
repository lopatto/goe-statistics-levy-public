module

public import Gaussian.AffineSpectralMeasure
public import Gaussian.InterpolationReferenceMeasure
import Gaussian.SpectralMeasureComparison

/-! Height-scale comparison for initial convex particle and reference laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private def centeredPoissonWeight (η x : ℝ) : ℝ := η/(x^2+η^2)

private theorem centeredPoissonWeight_nonneg {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ centeredPoissonWeight η x := by unfold centeredPoissonWeight; positivity

private theorem centeredPoissonWeight_le_four_of_half_abs_le {η x z : ℝ} (hη : 0 < η)
    (h : |x|/2 ≤ |z|) :
    centeredPoissonWeight η z ≤ 4*centeredPoissonWeight η x := by
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ |x|/2) (abs_nonneg _)).mpr h
  rw [div_pow,sq_abs,sq_abs] at hsq
  unfold centeredPoissonWeight
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : x^2+η^2 ≤ 4*(z^2+η^2) := by nlinarith only [hsq,sq_nonneg η]
  nlinarith only [mul_le_mul_of_nonneg_left he hη.le]

private theorem centeredPoissonWeight_le_two_of_abs_le_height {η x z : ℝ} (hη : 0 < η)
    (h : |x| ≤ η) :
    centeredPoissonWeight η z ≤ 2*centeredPoissonWeight η x := by
  have hsq := (sq_le_sq₀ (abs_nonneg x) hη.le).mpr h
  rw [sq_abs] at hsq
  unfold centeredPoissonWeight
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : x^2+η^2 ≤ 2*(z^2+η^2) := by nlinarith only [hsq,sq_nonneg z]
  nlinarith only [mul_le_mul_of_nonneg_left he hη.le]

private theorem centeredPoissonWeight_convexCombination_le {η x y a : ℝ} (hη : 0 < η)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (h : |x| ≤ η ∨ (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    centeredPoissonWeight η ((1-a)*x+a*y) ≤
      4*(centeredPoissonWeight η x+centeredPoissonWeight η y) := by
  rcases h with hSmall | hSign
  · have hB := centeredPoissonWeight_le_two_of_abs_le_height hη (z := (1-a)*x+a*y) hSmall
    linarith only [hB,centeredPoissonWeight_nonneg hη.le x,centeredPoissonWeight_nonneg hη.le y]
  · have hAc : 0 ≤ 1-a := sub_nonneg.mpr ha₁
    have he : |(1-a)*x+a*y| = (1-a)*|x|+a*|y| := by
      rcases hSign with hP | hN
      · rw [abs_of_nonneg hP.1,abs_of_nonneg hP.2,
          abs_of_nonneg (add_nonneg (mul_nonneg hAc hP.1) (mul_nonneg ha₀ hP.2))]
      · rw [abs_of_nonpos hN.1,abs_of_nonpos hN.2,
          abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hAc hN.1)
            (mul_nonpos_of_nonneg_of_nonpos ha₀ hN.2))]
        ring
    by_cases hHalf : a ≤ 1/2
    · have hAbs : |x|/2 ≤ |(1-a)*x+a*y| := by
        rw [he]
        have hA := mul_nonneg (by linarith only [hHalf] : 0 ≤ (1-a)-1/2) (abs_nonneg x)
        linarith only [hA,mul_nonneg ha₀ (abs_nonneg y)]
      have hB := centeredPoissonWeight_le_four_of_half_abs_le hη hAbs
      linarith only [hB,centeredPoissonWeight_nonneg hη.le y]
    · have hAbs : |y|/2 ≤ |(1-a)*x+a*y| := by
        rw [he]
        have hA := mul_nonneg (by linarith only [lt_of_not_ge hHalf] : 0 ≤ a-1/2) (abs_nonneg y)
        linarith only [hA,mul_nonneg hAc (abs_nonneg x)]
      have hB := centeredPoissonWeight_le_four_of_half_abs_le hη hAbs
      linarith only [hB,centeredPoissonWeight_nonneg hη.le x]

/-- At heights covering the central segment, a convex rank interpolation
inherits a common imaginary bound from the two input particle spectra. -/
theorem im_stieltjesVector_affineInitial_le {n : ℕ} (x y : Fin n → ℝ)
    {a η : ℝ} (hη : 0 < η) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hSign : ∀ i, |x i| ≤ η ∨ (0 ≤ x i ∧ 0 ≤ y i) ∨ (x i ≤ 0 ∧ y i ≤ 0)) :
    (stieltjesVector (affineSpectralPosition x (fun i => y i-x i) a) ⟨0,η⟩).im ≤
      4*((stieltjesVector x ⟨0,η⟩).im+(stieltjesVector y ⟨0,η⟩).im) := by
  let z : ℂ := ⟨0,η⟩
  have hEq (v : Fin n → ℝ) : (stieltjesVector v z).im =
      (n : ℝ)⁻¹ * ∑ i, centeredPoissonWeight η (v i) := by
    rw [stieltjesVector_im,Fintype.card_fin]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold centeredPoissonWeight
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    simp only [z,sub_zero,zero_sub,neg_mul_neg,pow_two]
  change (stieltjesVector _ z).im ≤ 4*((stieltjesVector x z).im+(stieltjesVector y z).im)
  rw [hEq,hEq,hEq]
  have hSum :
      (∑ i, centeredPoissonWeight η (affineSpectralPosition x (fun i => y i-x i) a i)) ≤
        4*((∑ i, centeredPoissonWeight η (x i))+(∑ i, centeredPoissonWeight η (y i))) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : affineSpectralPosition x (fun i => y i-x i) a i = (1-a)*x i+a*y i := by
      unfold affineSpectralPosition
      ring
    rw [he]
    exact centeredPoissonWeight_convexCombination_le hη ha₀ ha₁ (hSign i)
  exact (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq (by ring)

/-- Small relative Stieltjes matching error makes the imaginary parts of
the particle transform and the starting reference comparable in both directions. -/
theorem im_stieltjesVector_comparable_interpolationReference
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (particles : Fin n → ℝ) {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |particles i-path i| ≤ b)
    {z : ℂ} (hz : 0 < z.im) (hbz : b+L ≤ z.im/4) :
    let μ := interpolationReferenceMeasure p lo hi path particles
    let m := spectralMeasureStieltjes μ z
    let mN := stieltjesVector particles z
    m.im/2 ≤ mN.im ∧ m.im ≤ 2*mN.im ∧ mN.im ≤ 2*m.im := by
  intro μ m mN
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath particles
  have hB : 2*(b+L)/z.im ≤ 1/2 := (div_le_iff₀ hz).mpr (by linarith only [hbz])
  have hPos : 0 < m.im := spectralMeasureStieltjes_im_pos μ hz
  have hh := (norm_stieltjesVector_sub_interpolationReference_le hp₀ hp₁ h hPath particles hL hLip
    hb hRanks hz (by linarith only [hbz,hz])).trans (mul_le_mul_of_nonneg_right hB hPos.le)
  have hAbs := (Complex.abs_im_le_norm (mN-m)).trans hh
  rw [Complex.sub_im,abs_le] at hAbs
  exact ⟨by linarith only [hAbs.1],by linarith only [hAbs.1],by linarith only [hAbs.2,hPos]⟩

end LevyProbe
