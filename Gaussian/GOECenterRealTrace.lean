module

public import Gaussian.SpectralCDFRealComparison
public import Gaussian.GOESpectralPoissonAnchors
public import Gaussian.SemicircleSpectralMeasure
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! At the GOE endpoint the exact spectral symmetry controls only the needed real part. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The normalized semicircle transform has zero real part on the imaginary axis. -/
theorem re_semicircleSpectralMeasure_stieltjes_center {η : ℝ} (hη : 0 < η) :
    (spectralMeasureStieltjes semicircleSpectralMeasure ⟨0,η⟩).re = 0 := by
  let z : ℂ := ⟨0,η⟩
  let f (x : ℝ) := semicircleDensity x*(spectralCauchyKernel z x).re
  have hf (x : ℝ) : (spectralCauchyKernel z x).re = x/(x^2+η^2) := by
    rw [spectralCauchyKernel,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    change (x-0)/((x-0)*(x-0)+(0-η)*(0-η)) = _
    rw [sub_zero,zero_sub,neg_mul_neg,← pow_two,← pow_two]
  have hOdd (x : ℝ) : f (-x) = -f x := by
    unfold f
    rw [hf,hf,neg_sq,neg_div,mul_neg]
    simp only [semicircleDensity,neg_sq]
  have hChange := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp'
    (f := MeasurableEquiv.neg ℝ) f
  have hF : (fun x => f ((MeasurableEquiv.neg ℝ) x)) = fun x => -f x := funext hOdd
  rw [hF,integral_neg] at hChange
  have hZero : (∫ x, f x) = 0 := by linarith only [hChange]
  have hI := (integral_re (integrable_spectralCauchyKernel semicircleSpectralMeasure (z := z) hη)).symm
  change (spectralMeasureStieltjes semicircleSpectralMeasure z).re =
    ∫ x, (spectralCauchyKernel z x).re ∂semicircleSpectralMeasure at hI
  rw [hI,semicircleSpectralMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_semicircleDensity_native.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (semicircleDensity_nonneg_native _),smul_eq_mul,f] using hZero

/-- Dilation cancels from the inverse-height rate at the symmetry center. -/
theorem stieltjesVector_scale_center {n : ℕ} (v : Fin n → ℝ) {a η : ℝ} (ha : a ≠ 0) :
    stieltjesVector (a • v) ⟨0,η⟩ = (a : ℂ)⁻¹*stieltjesVector v ⟨0,η/a⟩ := by
  let z : ℂ := ⟨0,η/a⟩
  have hz : (a : ℂ)*z = ⟨0,η⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,z,mul_zero,zero_mul,sub_zero]
    · simp only [Complex.im_ofReal_mul,z]
      exact mul_div_cancel₀ _ ha
  have hK (i : Fin n) : spectralCauchyKernel ⟨0,η⟩ ((a • v) i) =
      (a:ℂ)⁻¹*spectralCauchyKernel z (v i) := by
    unfold spectralCauchyKernel
    rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,← hz,← mul_sub,mul_inv_rev,mul_comm]
  unfold stieltjesVector
  change ((Fintype.card (Fin n) : ℂ)⁻¹ * ∑ i, spectralCauchyKernel ⟨0,η⟩ ((a • v) i)) =
    (a : ℂ)⁻¹*((Fintype.card (Fin n) : ℂ)⁻¹ * ∑ i, spectralCauchyKernel z (v i))
  simp_rw [hK,← Finset.mul_sum]
  ring

/-- Both empirical half-line discrepancies give a real trace estimate
at the GOE center, including after any positive scalar dilation. -/
theorem abs_re_stieltjesVector_scaledGOE_center_le
    {n : ℕ} (hn : 0 < n) (M : UpperEntries n) {δ a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hCDF : ∀ E : ℝ, |(empiricalSpectralMeasure M).real (Iio E)-∫ x in Iio E, semicircleDensity x| ≤ δ ∧
      |(empiricalSpectralMeasure M).real (Iic E)-∫ x in Iio E, semicircleDensity x| ≤ δ) :
    |(stieltjesVector (a • ascendingGOEEigenvalue M) ⟨0,η⟩).re| ≤ 2*δ/η := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let D := empiricalSpectralMeasure M
  let z : ℂ := ⟨0,η/a⟩
  have hz : 0 < z.im := div_pos hη ha
  have hOpen (E : ℝ) : |D.real (Iio E)-semicircleSpectralMeasure.real (Iio E)| ≤ δ := by
    rw [semicircleSpectralMeasure_real_apply measurableSet_Iio]
    exact (hCDF E).1
  have hClosed (E : ℝ) : |D.real (Iic E)-semicircleSpectralMeasure.real (Iic E)| ≤ δ := by
    rw [semicircleSpectralMeasure_real_apply measurableSet_Iic,integral_Iic_eq_integral_Iio]
    exact (hCDF E).2
  have hStieltjes := abs_re_spectralMeasureStieltjes_sub_le_of_CDF D semicircleSpectralMeasure hClosed hOpen hz
  rw [show (spectralMeasureStieltjes semicircleSpectralMeasure z).re=0 from
    re_semicircleSpectralMeasure_stieltjes_center hz,sub_zero,
    spectralMeasureStieltjes_empirical_eq_ascending] at hStieltjes
  rw [stieltjesVector_scale_center _ ha.ne',← Complex.ofReal_inv,Complex.re_ofReal_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr ha.le)]
  refine (mul_le_mul_of_nonneg_left hStieltjes (inv_nonneg.mpr ha.le)).trans_eq ?_
  unfold z
  field_simp [ha.ne',hη.ne']

end LevyProbe
