module

public import Gaussian.DeformedShiftVeryHighT1
public import Gaussian.DeformedShiftGaussianDisplacement
public import Gaussian.DiagonalResolventComplex

/-! Uniform bounds for the full deformed covariance away from the real line. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

private theorem diagonalResolvent_reflect_shift {n : ℕ} (w : UpperEntries n) (i : Fin n) (E η : ℝ) :
    diagonalResolvent w i E (-η) = conj (diagonalResolvent w i E η) := by
  simpa [diagonalResolventComplex,Complex.mul_re,Complex.mul_im] using
    diagonalResolventComplex_conj w i ((E:ℂ)+(η:ℂ)*Complex.I)

private theorem norm_diagonalResolvent_le_abs_inv_shift {n : ℕ} (w : UpperEntries n) (i : Fin n)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) : ‖diagonalResolvent w i E η‖ ≤ |η|⁻¹ := by
  rcases lt_or_gt_of_ne hη with h | h
  · rw [show η = -(-η) by ring,diagonalResolvent_reflect_shift,Complex.norm_conj,abs_neg,abs_of_pos (neg_pos.mpr h)]
    exact norm_resolventEntry_le_inv_height w i i E (neg_pos.mpr h)
  · rw [abs_of_pos h]
    exact norm_resolventEntry_le_inv_height w i i E h

/-- The full covariance sums the centered site integrals against the
original bounded characteristic weight. -/
private theorem norm_shiftComplexResolventCovariance_le_of_site_bounds
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1) {z : ℂ} (hz : z.im ≠ 0)
    {B : ℝ} (hSite : ∀ i : Fin n, (∫ w,
      ‖diagonalResolvent w i z.re z.im-(∫ v, diagonalResolvent v i z.re z.im ∂μ)‖ ∂μ) ≤ B) :
    ‖shiftComplexResolventCovariance μ W z‖ ≤ (n:ℝ)*B := by
  let G (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i z.re z.im
  have hI (i : Fin n) : Integrable (G i) μ :=
    (integrable_const (|z.im|⁻¹:ℝ)).mono' (continuous_resolventEntry i i z.re z.im hz).measurable.aestronglyMeasurable
      (ae_of_all _ fun w => norm_diagonalResolvent_le_abs_inv_shift w i z.re hz)
  have hWI : Integrable W μ := (integrable_const (1:ℝ)).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hGI (i : Fin n) : Integrable (fun w => W w*G i w) μ :=
    (hI i).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have he := shiftComplexResolventCovariance_eq_height (μ:=μ) hW zero_le_one hWb z.re hz
  rw [Complex.re_add_im] at he
  rw [he]
  have hTrace (w : UpperEntries n) : Matrix.trace (resolventMatrix w z.re z.im) = ∑ i, G i w := rfl
  unfold shiftResolventCovariance
  simp_rw [hTrace,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hGI i),integral_finsetSum _ (fun i _ => hI i),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g:=fun _ : Fin n => B) fun i _ => ?_)).trans_eq ?_
  · rw [← integral_mul_const,← integral_sub (hGI i) (hWI.mul_const _)]
    simp_rw [← mul_sub]
    apply (norm_integral_le_of_norm_le ((hI i).sub (integrable_const _)).norm ?_).trans (hSite i)
    exact ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWb w)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- At every nonreal spectral parameter the full covariance has the
unconditional inverse-height bound. -/
theorem norm_shiftComplexResolventCovariance_le_inv_height {n : ℕ}
    {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) : ‖shiftComplexResolventCovariance μ W z‖ ≤ 2*(n:ℝ)/|z.im| := by
  refine (norm_shiftComplexResolventCovariance_le_of_site_bounds hW hWb hz (B:=2*|z.im|⁻¹) ?_).trans_eq (by ring)
  intro i
  let G (w : UpperEntries n) := diagonalResolvent w i z.re z.im
  have hNorm (w : UpperEntries n) : ‖G w‖ ≤ |z.im|⁻¹ := norm_diagonalResolvent_le_abs_inv_shift w i z.re hz
  have hG : Integrable G μ := (integrable_const (|z.im|⁻¹:ℝ)).mono'
    (continuous_resolventEntry i i z.re z.im hz).measurable.aestronglyMeasurable (ae_of_all _ hNorm)
  have hMean : ‖∫ w, G w ∂μ‖ ≤ |z.im|⁻¹ := by
    have hh := norm_integral_le_of_norm_le (μ:=μ) (integrable_const (|z.im|⁻¹:ℝ)) (ae_of_all _ hNorm)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  have hBound (w : UpperEntries n) : ‖G w-(∫ v, G v ∂μ)‖ ≤ 2*|z.im|⁻¹ :=
    (norm_sub_le _ _).trans ((add_le_add (hNorm w) hMean).trans_eq (by ring))
  exact (integral_mono (hG.sub (integrable_const _)).norm (integrable_const _) hBound).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

/-- Entry displacement supplies a second inverse-height factor for the
actual full covariance with any bounded weight. -/
theorem norm_shiftComplexResolventCovariance_le_of_entry_displacement
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (u : UpperEntries n) {W : UpperEntries n → ℂ} (hW : Measurable W) (hWb : ∀ w, ‖W w‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) {D : UpperEntries n → ℝ} (hD : Integrable D μ) (hD₀ : ∀ w, 0 ≤ D w)
    (hCover : ∀ w j, |w j-u j| ≤ D w) :
    ‖shiftComplexResolventCovariance μ W z‖ ≤ 2*(n:ℝ)^3/|z.im|^2*(∫ w, D w ∂μ) := by
  refine (norm_shiftComplexResolventCovariance_le_of_site_bounds hW hWb hz
    (B:=2*(n:ℝ)^2/|z.im|^2*(∫ w, D w ∂μ)) ?_).trans_eq (by ring)
  intro i
  rcases lt_or_gt_of_ne hz with h | h
  · have hEq (w : UpperEntries n) : diagonalResolvent w i z.re z.im =
        conj (diagonalResolvent w i z.re (-z.im)) := by
      simpa only [neg_neg] using diagonalResolvent_reflect_shift w i z.re (-z.im)
    simp_rw [hEq]
    rw [integral_conj,abs_of_neg h]
    simp_rw [← map_sub,Complex.norm_conj]
    exact integral_norm_centered_diagonalResolvent_le_of_entry_displacement u i z.re (neg_pos.mpr h) hD hD₀ hCover
  · rw [abs_of_pos h]
    exact integral_norm_centered_diagonalResolvent_le_of_entry_displacement u i z.re h hD hD₀ hCover

/-- In the original additive Gaussian deformation on a unit variance
window the full spectral phase covariance is uniformly inverse-square. -/
theorem norm_deformedShift_fullCovariance_spectralPhase_le_inv_height_sq
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let μ := gaussianFrom u t
    ‖shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s) z‖ ≤ 2*Real.sqrt 2*(n:ℝ)^5/|z.im|^2 := by
  intro μ
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  obtain ⟨hI,hD⟩ := integral_deformedShiftEntryDisplacement_le hn u ht
  have hh := norm_shiftComplexResolventCovariance_le_of_entry_displacement u
    (measurable_shiftSpectralPhase μ hf s) (fun w => (norm_shiftSpectralPhase μ f s w).le) hz hI
    (deformedShiftEntryDisplacement_nonneg u) (abs_sub_entry_le_deformedShiftEntryDisplacement u)
  have hD₁ : (∫ w, deformedShiftEntryDisplacement u w ∂gaussianFrom u t) ≤ (n:ℝ)^2*Real.sqrt 2 := by
    exact hD.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [ht₁])) (by positivity))
  exact hh.trans ((mul_le_mul_of_nonneg_left hD₁ (by positivity)).trans_eq (by ring))

end LevyProbe
