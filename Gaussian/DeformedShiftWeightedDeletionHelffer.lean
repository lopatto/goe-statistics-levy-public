module

public import Gaussian.DeformedShiftCovarianceHolomorphic
public import Gaussian.ShiftCovarianceCentering

/-! The exact weighted Helffer–Sjöstrand formula for the actual phase deletion. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace LevyProbe

/-- The full and deleted spectral tests are centered in their own actual laws. -/
def deformedShiftDeletionStatistic {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (i : Fin n) (w : UpperEntries n) : ℝ :=
  centeredShiftSpectralStatistic μ f w-
    centeredShiftSpectralStatistic (μ.map (fun v => zeroSites v {i})) f (zeroSites w {i})

theorem measurable_deformedShiftDeletionStatistic {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (deformedShiftDeletionStatistic μ f i) := by
  unfold deformedShiftDeletionStatistic centeredShiftSpectralStatistic
  exact ((measurable_shiftSpectralStatistic hf).sub_const _).sub
    (((measurable_shiftSpectralStatistic hf).sub_const _).comp (measurable_zeroSites {i}))

/-- The actual centered full-minus-minor trace is the paired centered
weight against the two padded traces. The fixed zero pole cancels. -/
theorem deformedShiftComplexDeletionCovariance_eq_centered_weight_padded
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hWI : Integrable W μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    let P (w : UpperEntries n) := zeroSites w {i}
    let X (w : UpperEntries n) := (resolventMatrix w z.re z.im).trace
    let Y (w : UpperEntries n) := (resolventMatrix (P w) z.re z.im).trace
    let C (w : UpperEntries n) := W w-(∫ v, W v ∂μ)
    deformedShiftComplexDeletionCovariance μ i W z =
      (∫ w, C w*X w ∂μ)-(∫ w, C w*Y w ∂μ) := by
  intro P X Y C
  let Z (w : UpperEntries n) := X w-Y w
  let D := deformedShiftDeletionTrace i z
  let S := helfferScalarResolvent 0 z.re z.im
  have hP₀ : Measurable P := measurable_zeroSites {i}
  have hCI : Integrable C μ := hWI.sub (integrable_const _)
  have hXW : Integrable (fun w => W w*X w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight measurable_id hWI z.re hz
  have hYW : Integrable (fun w => W w*Y w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight hP₀ hWI z.re hz
  have hXC : Integrable (fun w => C w*X w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight measurable_id hCI z.re hz
  have hYC : Integrable (fun w => C w*Y w) μ :=
    integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight hP₀ hCI z.re hz
  have hXI : Integrable X μ := by
    simpa only [id_eq,one_mul] using
      integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight (μ := μ)
        measurable_id (integrable_const (1:ℂ)) z.re hz
  have hYI : Integrable Y μ := by
    simpa only [one_mul] using integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight
      (μ := μ) hP₀ (integrable_const (1:ℂ)) z.re hz
  have hZI : Integrable Z μ := hXI.sub hYI
  have hZD (w : UpperEntries n) : D w = Z w+S := by
    have h := trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole w i z.re hz
    dsimp only [D,Z,X,Y,P,S,deformedShiftDeletionTrace]
    rw [h]
    ring
  have hzMean : (∫ w, D w ∂μ) = (∫ w, Z w ∂μ)+S := by
    simp_rw [hZD]
    rw [integral_add hZI (integrable_const _),integral_const,probReal_univ,one_smul]
  have hZc (w : UpperEntries n) : D w-(∫ v, D v ∂μ) = Z w-(∫ v, Z v ∂μ) := by
    rw [hzMean,hZD]
    ring
  have hWZ : Integrable (fun w => W w*Z w) μ := by
    simp only [Z,mul_sub]
    exact hXW.sub hYW
  change (∫ w, W w*(D w-(∫ v, D v ∂μ)) ∂μ) = _
  simp_rw [hZc]
  rw [integral_mul_sub_mean_eq_sub_mean_mul hWI hZI hWZ]
  change (∫ w, C w*(X w-Y w) ∂μ) = _
  simp_rw [mul_sub]
  rw [integral_sub hXC hYC]

/-- Inserting the true deleted statistic into an integrable weighted
expectation yields the exact centered minor resolvent covariance. -/
theorem integral_helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance_of_integrable_weight
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i W ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    Integrable F ∧ (∫ p, F p) = Complex.ofReal (2*Real.pi)*
      ∫ w, W w*Complex.ofReal (deformedShiftDeletionStatistic μ f i w) ∂μ := by
  intro F
  let P (w : UpperEntries n) := zeroSites w {i}
  let C (w : UpperEntries n) := W w-(∫ v, W v ∂μ)
  let X (w : UpperEntries n) := Complex.ofReal (shiftSpectralStatistic f w)
  let Y (w : UpperEntries n) := Complex.ofReal (shiftSpectralStatistic f (P w))
  let Z (w : UpperEntries n) := X w-Y w
  let I (T : UpperEntries n → UpperEntries n) (p : ℝ × ℝ) :=
    helfferDbarTwice f χ p.1 p.2*∫ w, C w*(resolventMatrix (T w) p.1 p.2).trace ∂μ
  have hP : Measurable P := measurable_zeroSites {i}
  have hCm : Measurable C := hW.sub_const _
  have hCI : Integrable C μ := hWI.sub (integrable_const _)
  have hI₁ := integral_helfferDbarTwice_mul_weighted_trace_comp_of_integrable_weight
    (μ := μ) measurable_id hCm hCI hf hχ hfS hχS he hχ₁ heven
  have hI₂ := integral_helfferDbarTwice_mul_weighted_trace_comp_of_integrable_weight
    (μ := μ) hP hCm hCI hf hχ hfS hχS he hχ₁ heven
  have hη : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    change ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.2 ≠ 0
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
    filter_upwards with x
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  have hEq : F =ᵐ[volume] I id-I P := by
    filter_upwards [hη] with p hp
    have hz : ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I).im ≠ 0 := by simpa [Complex.mul_im] using hp
    have h := deformedShiftComplexDeletionCovariance_eq_centered_weight_padded i hWI hz
    dsimp only [F,I,Pi.sub_apply]
    rw [h]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,
      mul_one,sub_zero,add_zero,zero_add,id_eq,P,C,mul_sub]
  have hStat (T : UpperEntries n → UpperEntries n) (hT : Measurable T)
      {B : UpperEntries n → ℂ} (hBI : Integrable B μ) :
      Integrable (fun w => B w*Complex.ofReal (shiftSpectralStatistic f (T w))) μ := by
    obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hfS
    refine hBI.mul_bdd (c := (n : ℝ)*M) (Complex.continuous_ofReal.measurable.comp
      ((measurable_shiftSpectralStatistic hf.continuous.measurable).comp hT)).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_shiftSpectralStatistic_le (fun x => by simpa only [Real.norm_eq_abs] using hM x) (T w)
  have hXi : Integrable X μ := by
    simpa only [X,one_mul,id_eq] using hStat id measurable_id (integrable_const (1:ℂ))
  have hYi : Integrable Y μ := by
    simpa only [Y,one_mul] using hStat P hP (integrable_const (1:ℂ))
  have hCX : Integrable (fun w => C w*X w) μ := hStat id measurable_id hCI
  have hCY : Integrable (fun w => C w*Y w) μ := hStat P hP hCI
  have hWZ : Integrable (fun w => W w*Z w) μ := by
    simp only [Z,mul_sub]
    exact (hStat id measurable_id hWI).sub (hStat P hP hWI)
  have hCenter (w : UpperEntries n) : Complex.ofReal (deformedShiftDeletionStatistic μ f i w) =
      Z w-(∫ v, Z v ∂μ) := by
    rw [show (∫ v, Z v ∂μ) = (∫ v, X v ∂μ)-(∫ v, Y v ∂μ) from integral_sub hXi hYi]
    simp only [deformedShiftDeletionStatistic,centeredShiftSpectralStatistic,Complex.ofReal_sub,X,Y,Z,
      integral_complex_ofReal]
    rw [integral_map hP.aemeasurable (measurable_shiftSpectralStatistic hf.continuous.measurable).aestronglyMeasurable]
    unfold P
    ring
  refine ⟨(hI₁.1.sub hI₂.1).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_sub' hI₁.1 hI₂.1,hI₁.2,hI₂.2]
  change Complex.ofReal (2*Real.pi)*(∫ w, C w*X w ∂μ)-Complex.ofReal (2*Real.pi)*(∫ w, C w*Y w ∂μ) = _
  simp_rw [hCenter]
  have hZI : Integrable Z μ := hXi.sub hYi
  rw [integral_mul_sub_mean_eq_sub_mean_mul hWI hZI hWZ]
  change _ = Complex.ofReal (2*Real.pi)*(∫ w, C w*(X w-Y w) ∂μ)
  simp_rw [mul_sub]
  rw [integral_sub hCX hCY,mul_sub]

/-- Moving a bounded sample weight across the exact Helffer–Sjöstrand
integral gives the genuine holomorphic deletion covariance. -/
theorem integral_helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : Measurable W)
    {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i W ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    Integrable F ∧ (∫ p, F p) = Complex.ofReal (2*Real.pi)*
      ∫ w, W w*Complex.ofReal (deformedShiftDeletionStatistic μ f i w) ∂μ := by
  have hWI : Integrable W μ := (integrable_const M).mono hW.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_of_nonneg hM] using hWM w)
  exact integral_helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance_of_integrable_weight
    i hW hWI hf hχ hfS hχS he hχ₁ heven

end LevyProbe
