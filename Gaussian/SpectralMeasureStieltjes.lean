module

public import Gaussian.Subordination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The positive-height Stieltjes transform of a real spectral measure. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The sign convention is the same as in the finite spectral transform. -/
def spectralCauchyKernel (z : ℂ) (x : ℝ) : ℂ := ((x : ℂ)-z)⁻¹

/-- The resolvent transform for continuous or mixed starting spectra. -/
def spectralMeasureStieltjes (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, spectralCauchyKernel z x ∂μ

theorem le_norm_pole_sub_of_im_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    z.im ≤ ‖(x : ℂ)-z‖ := by
  have h := Complex.abs_im_le_norm ((x : ℂ)-z)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hz] at h

theorem pole_sub_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    (x : ℂ)-z ≠ 0 :=
  norm_ne_zero_iff.mp (hz.trans_le (le_norm_pole_sub_of_im_pos hz x)).ne'

theorem continuous_spectralCauchyKernel {z : ℂ} (hz : 0 < z.im) :
    Continuous (spectralCauchyKernel z) := by
  unfold spectralCauchyKernel
  exact (Complex.continuous_ofReal.sub continuous_const).inv₀ (pole_sub_ne_zero_of_im_pos hz)

theorem norm_spectralCauchyKernel_le_inv_height {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖spectralCauchyKernel z x‖ ≤ z.im⁻¹ := by
  unfold spectralCauchyKernel
  rw [norm_inv]
  exact inv_anti₀ hz (le_norm_pole_sub_of_im_pos hz x)

theorem spectralCauchyKernel_im (z : ℂ) (x : ℝ) :
    (spectralCauchyKernel z x).im = z.im/‖(x : ℂ)-z‖^2 := by
  unfold spectralCauchyKernel
  rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,zero_sub,neg_neg,
    Complex.normSq_eq_norm_sq]

theorem integrable_spectralCauchyKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0 < z.im) : Integrable (spectralCauchyKernel z) μ :=
  Integrable.of_bound (continuous_spectralCauchyKernel hz).aestronglyMeasurable z.im⁻¹
    (ae_of_all _ (norm_spectralCauchyKernel_le_inv_height hz))

theorem spectralMeasureStieltjes_im_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    (spectralMeasureStieltjes μ z).im = ∫ x, z.im/‖(x : ℂ)-z‖^2 ∂μ := by
  have h := (integral_im (integrable_spectralCauchyKernel μ hz)).symm
  change (spectralMeasureStieltjes μ z).im = ∫ x, (spectralCauchyKernel z x).im ∂μ at h
  simpa only [spectralCauchyKernel_im] using h

/-- Moving a pole by less than half the spectral height costs a factor of
its displacement divided by the height times the reference Poisson kernel. -/
theorem norm_spectralCauchyKernel_sub_le_im_of_close {z : ℂ} (hz : 0 < z.im)
    {x y b : ℝ} (hb : 0 ≤ b) (hbη : b ≤ z.im/2) (hxy : |x-y| ≤ b) :
    ‖spectralCauchyKernel z x-spectralCauchyKernel z y‖ ≤
      (2*b/z.im)*(spectralCauchyKernel z y).im := by
  let u := (x : ℂ)-z
  let v := (y : ℂ)-z
  have hv : 0 < ‖v‖ := hz.trans_le (le_norm_pole_sub_of_im_pos hz y)
  have hu : 0 < ‖u‖ := hz.trans_le (le_norm_pole_sub_of_im_pos hz x)
  have he : v-u = ((y-x : ℝ):ℂ) := by unfold u v; push_cast; ring
  have hDist : ‖v-u‖ ≤ b := by
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hxy
  have hTri := norm_add_le (v-u) u
  rw [sub_add_cancel] at hTri
  have hHalf : ‖v‖/2 ≤ ‖u‖ := by
    have h := hbη.trans (div_le_div_of_nonneg_right (le_norm_pole_sub_of_im_pos hz y) (by norm_num))
    linarith only [hTri,hDist,h]
  have hEq : u⁻¹-v⁻¹ = (v-u)*(u⁻¹*v⁻¹) := by
    field_simp [norm_ne_zero_iff.mp hu.ne',norm_ne_zero_iff.mp hv.ne']
    <;> ring
  change ‖u⁻¹-v⁻¹‖ ≤ _
  rw [hEq,norm_mul,norm_mul,norm_inv,norm_inv,spectralCauchyKernel_im]
  calc
    _ ≤ b*((‖v‖/2)⁻¹*‖v‖⁻¹) := mul_le_mul hDist
      (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hv) hHalf) (inv_nonneg.mpr hv.le))
      (by positivity) hb
    _ = _ := by
      change b*((‖v‖/2)⁻¹*‖v‖⁻¹) = (2*b/z.im)*(z.im/‖v‖^2)
      field_simp [hv.ne',hz.ne']
      <;> ring

end LevyProbe
