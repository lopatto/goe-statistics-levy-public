module

public import Gaussian.DeformedShiftPaddedResolvent
public import Gaussian.ShiftHelfferCentered
import Local.CavityProduct

/-! Helffer–Sjöstrand for the centered full-minus-cavity statistic in LSY v4 Lemma 6.7. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace LevyProbe

private theorem integrable_trace_resolventMatrix_comp
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → UpperEntries n} (hS : Measurable S) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun u => Matrix.trace (resolventMatrix (S u) E η)) μ := by
  have hZ : Measurable (fun u : UpperEntries n => Matrix.trace (resolventMatrix u E η)) := by
    change Measurable (fun u : UpperEntries n => ∑ j, resolventEntry u j j E η)
    exact Finset.measurable_fun_sum _ fun j _ => (continuous_resolventEntry j j E η hη).measurable
  have hCap (u : UpperEntries n) : ‖Matrix.trace (resolventMatrix u E η)‖ ≤ (n : ℝ)*|η|⁻¹ := by
    rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ =>
      norm_helfferScalarResolvent_le_inv_height (eigenvalue u j) E hη).trans_eq (by simp)
  exact (integrable_const _).mono' (hZ.comp hS).aestronglyMeasurable
    (ae_of_all _ fun u => hCap (S u))

/-- The added zero eigenvalue contributes a constant pole, which disappears
from the centered trace of the padded principal minor. -/
theorem centered_paddedTrace_eq_centered_minorTrace
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let p (u : UpperEntries n) := zeroSites u {i}
    let Z (u : UpperEntries n) := Matrix.trace (resolventMatrix u E η)
    let M (u : UpperEntries n) := Matrix.trace (minorResolvent u i E η)
    Z (p w) - (∫ u, Z u ∂μ.map p) = M w-(∫ u, M u ∂μ) := by
  intro p Z M
  have hZ : Measurable Z := by
    change Measurable (fun u : UpperEntries n => ∑ j, resolventEntry u j j E η)
    exact Finset.measurable_fun_sum _ fun j _ => (continuous_resolventEntry j j E η hη).measurable
  have hP : Measurable p := measurable_zeroSites {i}
  have hEq (u : UpperEntries n) : Z (p u) = M u+helfferScalarResolvent 0 E η :=
    trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole u i E hη
  have hZPI : Integrable (fun u => Z (p u)) μ := integrable_trace_resolventMatrix_comp hP E hη
  have hMI : Integrable M μ := by
    have hM (u : UpperEntries n) : M u = Z (p u)-helfferScalarResolvent 0 E η := by rw [hEq]; ring
    exact (hZPI.sub (integrable_const _)).congr (ae_of_all _ fun u => (hM u).symm)
  rw [integral_map hP.aemeasurable hZ.aestronglyMeasurable]
  simp_rw [hEq]
  rw [integral_add hMI (integrable_const _), integral_const, probReal_univ, one_smul]
  ring

/-- The centered test difference equals the integral of the centered
full-minus-minor trace with the doubled Wirtinger numerator. -/
theorem integral_helfferDbarTwice_mul_centered_traceResolvent_sub_minor
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (w : UpperEntries n) (i : Fin n) :
    let p (u : UpperEntries n) := zeroSites u {i}
    let μ' := μ.map p
    let A (v : ℝ × ℝ) (u : UpperEntries n) := Matrix.trace (resolventMatrix u v.1 v.2) -
      Matrix.trace (minorResolvent u i v.1 v.2)
    let H (v : ℝ × ℝ) := helfferDbarTwice f χ v.1 v.2 * (A v w-(∫ u, A v u ∂μ))
    Integrable H ∧ (∫ v, H v) = Complex.ofReal (2*Real.pi)*
      Complex.ofReal (centeredShiftSpectralStatistic μ f w-centeredShiftSpectralStatistic μ' f (p w)) := by
  intro p μ' A H
  let _ : IsProbabilityMeasure μ' :=
    Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable |>.2 inferInstance
  let D (v : ℝ × ℝ) := helfferDbarTwice f χ v.1 v.2
  let Z (v : ℝ × ℝ) (u : UpperEntries n) := Matrix.trace (resolventMatrix u v.1 v.2)
  let K (ν : Measure (UpperEntries n)) (u : UpperEntries n) (v : ℝ × ℝ) :=
    D v*Z v u-D v*(∫ b, Z v b ∂ν)
  have hK (ν : Measure (UpperEntries n)) [IsProbabilityMeasure ν] (u : UpperEntries n) :
      Integrable (K ν u) ∧ (∫ v, K ν u v) = Complex.ofReal (2*Real.pi)*
        Complex.ofReal (centeredShiftSpectralStatistic ν f u) := by
    have hF : Integrable (fun v => D v*Z v u) := by
      simp_rw [D,Z,trace_resolventMatrix_eq_sum_helfferScalarResolvent,Finset.mul_sum]
      exact integrable_finsetSum _ fun j _ =>
        integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he hflat (eigenvalue u j)
    have hU := integral_helfferDbarTwice_mul_weighted_trace (μ := ν) hf hχ hfs hχs he hflat heven
      (W := fun _ => 1) measurable_const zero_le_one (fun _ => norm_one.le)
    have hU₁ : Integrable (fun v => D v*(∫ b, Z v b ∂ν)) := by
      simpa only [D,Z,one_mul] using hU.1
    have hU₂ : (∫ v, D v*(∫ b, Z v b ∂ν)) = Complex.ofReal (2*Real.pi)*
        Complex.ofReal (∫ b, shiftSpectralStatistic f b ∂ν) := by
      simpa only [D,Z,one_mul,integral_complex_ofReal] using hU.2
    refine ⟨hF.sub hU₁,?_⟩
    unfold K
    rw [integral_sub hF hU₁,hU₂]
    change (∫ v : ℝ × ℝ, helfferDbarTwice f χ v.1 v.2 *
      Matrix.trace (resolventMatrix u v.1 v.2)) - _ = _
    rw [integral_helfferDbarTwice_mul_trace_resolventMatrix hf hχ hfs hχs he hflat heven u]
    simp only [centeredShiftSpectralStatistic,shiftSpectralStatistic,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have hNe : ∀ᵐ v : ℝ × ℝ, v.2 ≠ 0 := by
    change ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), v.2 ≠ 0
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
    filter_upwards with x
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  have hModel : H =ᵐ[volume] K μ w - K μ' (p w) := by
    filter_upwards [hNe] with v hv
    let G (u : UpperEntries n) := Matrix.trace (minorResolvent u i v.1 v.2)
    have hEq := centered_paddedTrace_eq_centered_minorTrace (μ := μ) w i v.1 hv
    change Z v (p w) - (∫ u, Z v u ∂μ') = G w-(∫ u, G u ∂μ) at hEq
    have hZi : Integrable (Z v) μ := integrable_trace_resolventMatrix_comp measurable_id v.1 hv
    have hZpi : Integrable (fun u => Z v (p u)) μ :=
      integrable_trace_resolventMatrix_comp (measurable_zeroSites {i}) v.1 hv
    have hG (u : UpperEntries n) : G u = Z v (p u)-helfferScalarResolvent 0 v.1 v.2 := by
      rw [show Z v (p u) = G u+helfferScalarResolvent 0 v.1 v.2 from
        trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole u i v.1 hv]
      ring
    have hGi : Integrable G μ := (hZpi.sub (integrable_const _)).congr (ae_of_all _ fun u => (hG u).symm)
    change D v*(Z v w-G w-(∫ u, Z v u-G u ∂μ)) = _
    rw [integral_sub hZi hGi]
    simp only [Pi.sub_apply,K]
    linear_combination D v * hEq
  have h₁ := hK μ w
  have h₂ := hK μ' (p w)
  refine ⟨(h₁.1.sub h₂.1).congr hModel.symm,?_⟩
  rw [integral_congr_ae hModel,integral_sub' h₁.1 h₂.1,h₁.2,h₂.2,Complex.ofReal_sub,mul_sub]

end LevyProbe
