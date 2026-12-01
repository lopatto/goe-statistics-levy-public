module

public import Gaussian.GOEShiftComplexLoop

/-! Spectral trace identities after a measurable matrix map, used for the real cavity. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff Matrix

namespace LevyProbe

/-- The spectral expansion of the weighted trace after a measurable
matrix map, retaining the original ensemble for the weight. -/
def shiftComplexWeightedTraceComp
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) (S : Ω → UpperEntries n)
    (W : Ω → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, shiftWeightedComplexPole μ (fun w => eigenvalue (S w) i) W 1 z

private theorem integrable_mul_helfferScalarResolvent_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℂ} (hWI : Integrable W μ) {v : Ω → ℝ} (hv : Measurable v)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun w => W w*helfferScalarResolvent (v w) E η) μ := by
  have hm : Measurable (fun w => helfferScalarResolvent (v w) E η) := by
    unfold helfferScalarResolvent
    fun_prop
  exact hWI.mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ fun w => norm_helfferScalarResolvent_le_inv_height (v w) E hη)

theorem integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hWI : Integrable W μ)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun w => W w*(resolventMatrix (S w) E η).trace) μ := by
  simp_rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent,Finset.mul_sum]
  exact integrable_finsetSum _ (fun j _ =>
    integrable_mul_helfferScalarResolvent_of_integrable hWI ((measurable_eigenvalue j).comp hS) E hη)

theorem integrable_shiftComplexWeightedTraceComp_integrand
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun w => W w*(resolventMatrix (S w) E η).trace) μ := by
  have hWI : Integrable W μ := (integrable_const M).mono hW.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_of_nonneg hM] using hWM w)
  exact integrable_shiftComplexWeightedTraceComp_integrand_of_integrable_weight hS hWI E hη

theorem shiftComplexWeightedTraceComp_eq_integral_trace
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    shiftComplexWeightedTraceComp μ S W ((E : ℂ)+(η : ℂ)*Complex.I) =
      ∫ w, W w*(resolventMatrix (S w) E η).trace ∂μ := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : z.im ≠ 0 := by simpa [z,Complex.mul_im] using hη
  have hI (i : Fin n) : Integrable (fun w => W w*(((eigenvalue (S w) i : ℂ)-z)⁻¹)^1) μ := by
    simpa only [Function.comp_def] using
      integrable_shiftWeightedComplexPole_integrand (μ := μ) ((measurable_eigenvalue i).comp hS)
        hW hM hWM 1 hz
  unfold shiftComplexWeightedTraceComp shiftWeightedComplexPole
  change (∑ i, ∫ w, W w*(((eigenvalue (S w) i : ℂ)-z)⁻¹)^1 ∂μ) = _
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply integral_congr_ae
  filter_upwards with w
  rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent,Finset.mul_sum]
  simp only [z,pow_one,sub_add_eq_sub_sub,helfferScalarResolvent]

theorem differentiableOn_shiftComplexWeightedTraceComp
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M) :
    DifferentiableOn ℂ (shiftComplexWeightedTraceComp μ S W) {z : ℂ | z.im ≠ 0} := by
  unfold shiftComplexWeightedTraceComp
  exact DifferentiableOn.fun_sum fun i _ =>
    differentiableOn_shiftWeightedComplexPole ((measurable_eigenvalue i).comp hS) hW hM hWM 1

/-- The weighted Helffer–Sjöstrand formula works for a measurable
matrix map even when the test weight depends on the original sample. -/
theorem integral_helfferDbarTwice_mul_weighted_trace_comp_of_integrable_weight
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hW : Measurable W) (hWI : Integrable W μ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Set.Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w*(resolventMatrix (S w) p.1 p.2).trace ∂μ
    Integrable F ∧ (∫ p, F p) = Complex.ofReal (2*Real.pi)*
      ∫ w, W w*(shiftSpectralStatistic f (S w) : ℂ) ∂μ := by
  intro F
  let V (i : Fin n) (w : Ω) := eigenvalue (S w) i
  let H (i : Fin n) (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*
    ∫ w, W w*helfferScalarResolvent (V i w) p.1 p.2 ∂μ
  have hH (i : Fin n) : Integrable (H i) volume ∧
      (∫ p, H i p) = Complex.ofReal (2*Real.pi)*∫ w, W w*(f (V i w) : ℂ) ∂μ := by
    simpa only [H,V,Function.comp_def] using integral_helfferDbarTwice_mul_weighted_resolvent_of_integrable_weight
      (μ := μ) hf hχ hfs hχs he hflat heven ((measurable_eigenvalue i).comp hS) hW hWI
  have hEq : F =ᵐ[volume] fun p => ∑ i, H i p := by
    have hη : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
      change ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.2 ≠ 0
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
      filter_upwards with x
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
    filter_upwards [hη] with p hp
    have hRi (i : Fin n) : Integrable (fun w => W w*helfferScalarResolvent (V i w) p.1 p.2) μ :=
      integrable_mul_helfferScalarResolvent_of_integrable hWI ((measurable_eigenvalue i).comp hS) p.1 hp
    simp only [F,H,trace_resolventMatrix_eq_sum_helfferScalarResolvent,Finset.mul_sum,V]
    rw [integral_finsetSum _ (fun i _ => hRi i),Finset.mul_sum]
  have hV (i : Fin n) : Integrable (fun w => W w*(f (V i w) : ℂ)) μ := by
    obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hfs
    exact hWI.mul_bdd (Complex.continuous_ofReal.measurable.comp
      (hf.continuous.measurable.comp ((measurable_eigenvalue i).comp hS))).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Complex.norm_real]; exact hB _)
  refine ⟨(integrable_finsetSum _ (fun i _ => (hH i).1)).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_finsetSum _ (fun i _ => (hH i).1)]
  simp_rw [(fun i => (hH i).2),← Finset.mul_sum]
  congr 1
  simp only [shiftSpectralStatistic,Complex.ofReal_sum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hV i)]

/-- The weighted Helffer–Sjöstrand formula works for a measurable
matrix map even when the test weight depends on the original sample. -/
theorem integral_helfferDbarTwice_mul_weighted_trace_comp
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) {W : Ω → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Set.Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w*(resolventMatrix (S w) p.1 p.2).trace ∂μ
    Integrable F ∧ (∫ p, F p) = Complex.ofReal (2*Real.pi)*
      ∫ w, W w*(shiftSpectralStatistic f (S w) : ℂ) ∂μ := by
  have hWI : Integrable W μ := (integrable_const M).mono hW.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_of_nonneg hM] using hWM w)
  exact integral_helfferDbarTwice_mul_weighted_trace_comp_of_integrable_weight hS hW hWI hf hχ hfs hχs he hflat heven

end LevyProbe
