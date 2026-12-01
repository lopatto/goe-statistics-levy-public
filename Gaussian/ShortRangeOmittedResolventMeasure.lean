module

public import Gaussian.ShortRangeOmittedResolventKernels
public import Gaussian.SpectralMeasureStieltjes
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the real reciprocal estimates against the reference and empirical spectra. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

theorem continuous_shortRangeRealResolvent {η : ℝ} (hη : 0 < η) (E : ℝ) :
    Continuous (fun x : ℝ => shortRangeRealResolvent η (E-x)) := by
  unfold shortRangeRealResolvent
  have h : Continuous (fun x : ℝ => E-x) := continuous_const.sub continuous_id
  exact h.div ((h.pow 2).add continuous_const)
    (fun x => (shortRangeResolvent_denom_pos (d:=E-x) hη).ne')

theorem continuous_shortRangePoisson {η : ℝ} (hη : 0 < η) (E : ℝ) :
    Continuous (fun x : ℝ => shortRangePoisson η (E-x)) := by
  unfold shortRangePoisson
  have h : Continuous (fun x : ℝ => E-x) := continuous_const.sub continuous_id
  exact continuous_const.div ((h.pow 2).add continuous_const)
    (fun x => (shortRangeResolvent_denom_pos (d:=E-x) hη).ne')

theorem integrable_shortRangeRealResolvent (μ : Measure ℝ) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) (E : ℝ) :
    Integrable (fun x : ℝ => shortRangeRealResolvent η (E-x)) μ :=
  Integrable.of_bound (continuous_shortRangeRealResolvent hη E).aestronglyMeasurable η⁻¹
    (ae_of_all _ (fun x => abs_shortRangeRealResolvent_le_inv hη (E-x)))

theorem integrable_shortRangePoisson (μ : Measure ℝ) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) (E : ℝ) :
    Integrable (fun x : ℝ => shortRangePoisson η (E-x)) μ := by
  apply Integrable.of_bound (continuous_shortRangePoisson hη E).aestronglyMeasurable η⁻¹
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (shortRangePoisson_nonneg hη.le _)]
    exact shortRangePoisson_le_inv hη _

theorem integrableOn_shortRangeReciprocal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L) (E : ℝ)
    (hGap : ∀ x ∈ S, L ≤ |E-x|) : IntegrableOn (fun x : ℝ => (E-x)⁻¹) S μ := by
  apply Integrable.of_bound
    ((measurable_const.sub (measurable_id : Measurable (fun x : ℝ => x))).inv.aestronglyMeasurable)
    L⁻¹
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_eq_abs]
  change |(E-x)⁻¹| ≤ L⁻¹
  rw [abs_inv]
  exact inv_anti₀ hL (hGap x hx)

theorem integral_shortRangeResolvent_parts (μ : Measure ℝ) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) (E : ℝ) :
    let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
    (∫ x, shortRangeRealResolvent η (E-x) ∂μ) = -(spectralMeasureStieltjes μ z).re ∧
      (∫ x, shortRangePoisson η (E-x) ∂μ) = (spectralMeasureStieltjes μ z).im := by
  intro z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hi := integrable_spectralCauchyKernel μ hz
  have hr (x : ℝ) : (spectralCauchyKernel z x).re = -shortRangeRealResolvent η (E-x) :=
    (shortRangeResolvent_complex_parts E η x).1
  have hm (x : ℝ) : (spectralCauchyKernel z x).im = shortRangePoisson η (E-x) :=
    (shortRangeResolvent_complex_parts E η x).2
  constructor
  · have h := integral_re hi
    change (∫ x, (spectralCauchyKernel z x).re ∂μ) = (spectralMeasureStieltjes μ z).re at h
    simp_rw [hr,integral_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  · have h := integral_im hi
    change (∫ x, (spectralCauchyKernel z x).im ∂μ) = (spectralMeasureStieltjes μ z).im at h
    simpa only [hm] using h

theorem sum_shortRangeResolvent_parts {ι : Type*} [Fintype ι] (v : ι → ℝ) (E η : ℝ) :
    let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
    (Fintype.card ι:ℝ)⁻¹*∑ j, shortRangeRealResolvent η (E-v j) =
      -(stieltjesVector v z).re ∧
    (Fintype.card ι:ℝ)⁻¹*∑ j, shortRangePoisson η (E-v j) =
      (stieltjesVector v z).im := by
  intro z
  have hr (x : ℝ) : (((x:ℂ)-z)⁻¹).re = -shortRangeRealResolvent η (E-x) :=
    (shortRangeResolvent_complex_parts E η x).1
  have hi (x : ℝ) : (((x:ℂ)-z)⁻¹).im = shortRangePoisson η (E-x) :=
    (shortRangeResolvent_complex_parts E η x).2
  have hN : (Fintype.card ι:ℂ)⁻¹ = ((Fintype.card ι:ℝ)⁻¹:ℝ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  constructor
  · rw [stieltjesVector,hN,Complex.re_ofReal_mul,Complex.re_sum]
    simp_rw [hr,Finset.sum_neg_distrib,mul_neg,neg_neg]
  · rw [stieltjesVector,hN,Complex.im_ofReal_mul,Complex.im_sum]
    simp_rw [hi]

theorem abs_setIntegral_sub_le_of_abs_le {μ : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {f g b : ℝ → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) (hb : IntegrableOn b S μ)
    (hPoint : ∀ x ∈ S, |f x-g x| ≤ b x) :
    |(∫ x in S, f x ∂μ)-(∫ x in S, g x ∂μ)| ≤ ∫ x in S, b x ∂μ := by
  rw [← integral_sub hf hg]
  have hInt : Integrable (fun x => |f x-g x|) (μ.restrict S) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  calc
    _ ≤ ∫ x in S, |f x-g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=μ.restrict S) (fun x => f x-g x)
    _ ≤ _ := integral_mono_ae hInt hb ((ae_restrict_mem hS).mono hPoint)

/-- LSY (3.55) for the continuous tail: changing from the reciprocal to the real regularized
kernel only costs height over the distance to the omitted tail. -/
theorem abs_setIntegral_reciprocal_sub_realResolvent_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) {η G : ℝ} (hη : 0 < η) (hηG : η ≤ G)
    (E : ℝ) (hGap : ∀ x ∈ S, G ≤ |E-x|) :
    |(∫ x in S, (E-x)⁻¹ ∂μ)-(∫ x in S, shortRangeRealResolvent η (E-x) ∂μ)| ≤
      2*(η/G)*(∫ x, shortRangePoisson G (E-x) ∂μ) := by
  let p (x : ℝ) := shortRangePoisson G (E-x)
  have hp : Integrable p μ := integrable_shortRangePoisson μ (hη.trans_le hηG) E
  have hc : 0 ≤ 2*(η/G) := mul_nonneg (by norm_num) (div_nonneg hη.le (hη.le.trans hηG))
  calc
    _ ≤ ∫ x in S, 2*(η/G)*p x ∂μ := abs_setIntegral_sub_le_of_abs_le hS
      (integrableOn_shortRangeReciprocal μ hS (hη.trans_le hηG) E hGap)
      (integrable_shortRangeRealResolvent μ hη E).integrableOn (hp.const_mul _).integrableOn
      (fun x hx => abs_inv_sub_shortRangeRealResolvent_le hη hηG (hGap x hx))
    _ = 2*(η/G)*(∫ x in S, p x ∂μ) := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hp (ae_of_all _ fun x => shortRangePoisson_nonneg (hη.trans_le hηG).le _)) hc

/-- LSY (3.58): moving the energy to the classical location off the short interval costs the
rigidity displacement divided by the short-range radius. -/
theorem abs_setIntegral_reciprocal_sub_reciprocal_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) {E E' e L : ℝ}
    (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L/2) (hMove : |E-E'| ≤ e)
    (hGap : ∀ x ∈ S, L ≤ |E'-x|) :
    |(∫ x in S, (E-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤
      4*(e/L)*(∫ x, shortRangePoisson L (E'-x) ∂μ) := by
  let p (x : ℝ) := shortRangePoisson L (E'-x)
  have hp : Integrable p μ := integrable_shortRangePoisson μ hL E'
  have hFar (x : ℝ) (hx : x ∈ S) : L/2 ≤ |E-x| := by
    have hTri : |E'-x| ≤ |E-x|+e := calc
      _ = |(E-x)+(E'-E)| := by congr 1; ring
      _ ≤ |E-x|+|E'-E| := abs_add_le ..
      _ ≤ _ := by rw [abs_sub_comm E' E]; exact add_le_add_right hMove _
    linarith only [hTri,hGap x hx,heL]
  calc
    _ ≤ ∫ x in S, 4*(e/L)*p x ∂μ := abs_setIntegral_sub_le_of_abs_le hS
      (integrableOn_shortRangeReciprocal μ hS (half_pos hL) E hFar)
      (integrableOn_shortRangeReciprocal μ hS hL E' hGap) (hp.const_mul _).integrableOn
      (fun x hx => abs_inv_sub_inv_le_shortRangePoisson hL he heL
        (by rw [show (E-x)-(E'-x) = E-E' by ring]; exact hMove) (hGap x hx))
    _ = 4*(e/L)*(∫ x in S, p x ∂μ) := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hp (ae_of_all _ fun x => shortRangePoisson_nonneg hL.le _)) (by positivity)

end LevyProbe
