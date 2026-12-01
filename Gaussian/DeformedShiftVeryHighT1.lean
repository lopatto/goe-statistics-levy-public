module

public import Gaussian.DeformedShiftT1SolvedBound
public import Comparison.ResolventVariation
import Gaussian.GOEConditioning

/-! The very high cutoff has the extra reciprocal height from comparing
the resolvent to the deterministic initial matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The expected inverse-square response has a global high-height bound,
without any lower bulk density premise. -/
theorem norm_deformedShiftExpectedSchurResponse_le_inv_height_sq
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedShiftExpectedSchurResponse u t z‖ ≤ t/|z.im|^2 := by
  let a := |z.im|
  let N := (n : ℝ)
  have ha : 0 < a := abs_pos.mpr hz
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hTerm (i : Fin n) : ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹^2‖ ≤ 1/a^2 := by
    rw [norm_pow,norm_inv,inv_pow,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha _)
      (pow_le_pow_left₀ ha.le (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz) _)
  have hSum : ‖∑ i : Fin n, (deformedShiftMeanSchurDenominator u i t z)⁻¹^2‖ ≤
      ∑ _ : Fin n, 1/a^2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hTerm i)
  unfold deformedShiftExpectedSchurResponse
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change t/N*(N*(1/a^2)) = t/a^2
  field_simp [hN.ne',ha.ne']

/-- At positive height the centered diagonal's L¹ norm compares to the
fixed initial resolvent and therefore has two reciprocal heights. -/
theorem integral_norm_centered_diagonalResolvent_le_of_entry_displacement
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (u : UpperEntries n) (i : Fin n) (E : ℝ) {a : ℝ} (ha : 0 < a)
    {D : UpperEntries n → ℝ} (hD : Integrable D μ) (hD₀ : ∀ w, 0 ≤ D w)
    (hCover : ∀ w j, |w j-u j| ≤ D w) :
    let G (w : UpperEntries n) := diagonalResolvent w i E a
    (∫ w, ‖G w-(∫ v, G v ∂μ)‖ ∂μ) ≤ 2*(n : ℝ)^2/a^2*(∫ w, D w ∂μ) := by
  intro G
  let F (w : UpperEntries n) := G w-G u
  let c := (n : ℝ)^2/a^2
  have hGm : Measurable G := (continuous_resolventEntry i i E a ha.ne').measurable
  have hG : Integrable G μ := (integrable_const a⁻¹).mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i E ha)
  have hF : Integrable F μ := hG.sub (integrable_const _)
  have hBound (w : UpperEntries n) : ‖F w‖ ≤ c*D w := by
    have h := norm_resolventEntry_sub_matrix_le u w i i E ha (hD₀ w) (hCover w)
    rw [norm_sub_rev] at h
    exact h.trans_eq (by unfold c; ring)
  have hMean : ‖∫ w, F w ∂μ‖ ≤ c*(∫ w, D w ∂μ) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hD.const_mul _) (ae_of_all _ hBound)
  have he : (∫ w, F w ∂μ) = (∫ w, G w ∂μ)-G u := by
    unfold F
    rw [integral_sub hG (integrable_const _),integral_const,probReal_univ,one_smul]
  have hPoint (w : UpperEntries n) : ‖G w-(∫ v, G v ∂μ)‖ ≤
      c*D w+c*(∫ v, D v ∂μ) := by
    rw [show G w-(∫ v, G v ∂μ) = F w-(∫ v, F v ∂μ) by rw [he]; unfold F; ring]
    exact (norm_sub_le _ _).trans (add_le_add (hBound w) hMean)
  calc
    _ ≤ ∫ w, c*D w+c*(∫ v, D v ∂μ) ∂μ :=
      integral_mono (hG.sub (integrable_const _)).norm ((hD.const_mul _).add (integrable_const _)) hPoint
    _ = _ := by
      rw [integral_add (hD.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
      unfold c
      ring

/-- The actual full T1 residual is at most an inverse-square height
multiple of the expected entry displacement on the very high contour. -/
theorem norm_deformedShiftT1SolvedResidual_le_very_high_of_displacement
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (htz : t ≤ |z.im|^2/2) {D : UpperEntries n → ℝ} (hD : Integrable D (gaussianFrom u t))
    (hD₀ : ∀ w, 0 ≤ D w) (hCover : ∀ w j, |w j-u j| ≤ D w) :
    ‖deformedShiftT1SolvedResidual u t f s z‖ ≤
      14*(n : ℝ)^3/|z.im|^2*(∫ w, D w ∂gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hUpper (s : ℝ) (z : ℂ) (hz : 0 < z.im) (htz : t ≤ z.im^2/2) :
      ‖deformedShiftT1SolvedResidual u t f s z‖ ≤
        14*(n : ℝ)^3/z.im^2*(∫ w, D w ∂μ) := by
    let G (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i z.re z.im-
      (∫ v, diagonalResolvent v i z.re z.im ∂μ)
    let W := shiftSpectralPhase μ f s
    let P (i : Fin n) := deformedShiftMinorPhase μ f i s
    let C := 2*(n : ℝ)^2/z.im^2*(∫ w, D w ∂μ)
    let Q := deformedShiftExpectedSchurResponse u t z
    let Z := shiftComplexResolventCovariance μ W z
    let T := deformedShiftT2PhaseCovarianceComplex μ f s z
    have hC : 0 ≤ C := by unfold C; exact mul_nonneg (by positivity) (integral_nonneg hD₀)
    have hG (i : Fin n) : Integrable (G i) μ := by
      refine ((integrable_const (z.im⁻¹:ℝ)).mono'
        (continuous_resolventEntry i i z.re z.im hz.ne').measurable.aestronglyMeasurable
        (ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i z.re hz)).sub (integrable_const _)
    have hBounds (i : Fin n) : (∫ w, ‖G i w‖ ∂μ) ≤ C :=
      integral_norm_centered_diagonalResolvent_le_of_entry_displacement u i z.re hz hD hD₀ hCover
    have hP (i : Fin n) : ‖∫ w, G i w*P i w ∂μ‖ ≤ C :=
      (norm_integral_le_of_norm_le (hG i).norm (ae_of_all _ fun w => by
        rw [norm_mul,norm_deformedShiftMinorPhase,mul_one])).trans (hBounds i)
    have hT (i : Fin n) : ‖∫ w, G i w*(W w-P i w) ∂μ‖ ≤ 2*C := by
      refine (norm_integral_le_of_norm_le ((hG i).norm.const_mul 2) (ae_of_all _ fun w => ?_)).trans ?_
      · rw [norm_mul,mul_comm (2:ℝ)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
        rw [norm_shiftSpectralPhase,norm_deformedShiftMinorPhase]
        norm_num
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hBounds i) (by norm_num)
    have hT₀ := deformedShiftT2PhaseCovarianceComplex_eq_height μ f s z.re z.im
    rw [Complex.re_add_im] at hT₀
    have hT₁ : ‖T‖ ≤ (n : ℝ)*(2*C) := by
      change ‖deformedShiftT2PhaseCovarianceComplex μ f s z‖ ≤ _
      rw [hT₀]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hT i)).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hZ₀ := shiftComplexResolventCovariance_eq_height (μ := μ)
      (measurable_shiftSpectralPhase μ hf s) zero_le_one (fun w => (norm_shiftSpectralPhase μ f s w).le)
      z.re hz.ne'
    rw [Complex.re_add_im] at hZ₀
    have he := shiftResolventCovariance_eq_minor_phase_split (μ := μ) hf s z.re hz
    dsimp only at he
    rw [← hZ₀,← hT₀] at he
    have hPSum : ‖∑ i : Fin n, ∫ w, G i w*P i w ∂μ‖ ≤ (n : ℝ)*C := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hP i)).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hZ₁ : ‖Z‖ ≤ (n : ℝ)*(3*C) := by
      change ‖shiftComplexResolventCovariance μ W z‖ ≤ _
      rw [he]
      exact ((norm_add_le _ _).trans (add_le_add hPSum hT₁)).trans_eq (by ring)
    have hQ₀ : ‖Q‖ ≤ 1/2 := by
      refine (norm_deformedShiftExpectedSchurResponse_le_inv_height_sq hn u ht hz.ne').trans ?_
      rw [abs_of_pos hz]
      exact (div_le_iff₀ (pow_pos hz _)).2 (htz.trans_eq (by ring))
    have hStab : 1/2 ≤ ‖1-Q‖ := by
      have h := (norm_add_le (1-Q) Q)
      rw [sub_add_cancel,norm_one] at h
      linarith only [h,hQ₀]
    have hT₂ : ‖T/(1-Q)‖ ≤ ((n : ℝ)*(2*C))/(1/2) := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right hT₁ (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num : 0 < (1:ℝ)/2) hStab)
    change ‖Z-T/(1-Q)‖ ≤ _
    refine ((norm_sub_le _ _).trans (add_le_add hZ₁ hT₂)).trans_eq ?_
    unfold C
    ring
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hC := hUpper (-s) (conj z) hc (by simpa only [Complex.conj_im,abs_of_neg h] using htz)
    have hE := deformedShiftT1SolvedResidual_conj u t hf s (z := conj z) hc.ne'
    rw [Complex.conj_conj] at hE
    rw [hE,Complex.norm_conj]
    simpa only [Complex.conj_im,abs_of_neg h] using hC
  · simpa only [abs_of_pos h] using hUpper s z h (by simpa only [abs_of_pos h] using htz)

end LevyProbe
