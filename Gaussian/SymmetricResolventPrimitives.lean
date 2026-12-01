module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Cancellation of constant and linear weights in a symmetric resolvent interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

theorem integral_spectralCauchyKernel_sq_eq_endpoints
    {w : ℂ} (hw : 0 < w.im) (a b : ℝ) :
    (∫ x in a..b, (spectralCauchyKernel w x)^2) =
      spectralCauchyKernel w a-spectralCauchyKernel w b := by
  have hD (x : ℝ) : HasDerivAt (fun x => -spectralCauchyKernel w x)
      ((spectralCauchyKernel w x)^2) x := by
    have hX := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    have hP : HasDerivAt (fun x : ℝ => (x : ℂ)-w) (1 : ℂ) x := by
      simpa only [Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one] using hX.sub_const w
    have hi := (hP.inv (pole_sub_ne_zero_of_im_pos hw x)).neg
    have hfun : (-(fun x : ℝ => (x : ℂ)-w)⁻¹) =
        fun x => -spectralCauchyKernel w x := by funext x; rfl
    rw [hfun] at hi
    simpa only [spectralCauchyKernel,neg_div,neg_neg,one_div,inv_pow] using hi
  have hI : IntervalIntegrable (fun x => (spectralCauchyKernel w x)^2) volume a b :=
    ((continuous_spectralCauchyKernel hw).pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) hI]
  ring

theorem integral_spectralCauchyKernel_eq_log_sub {w : ℂ} (hw : 0 < w.im) (a b : ℝ) :
    (∫ x in a..b, spectralCauchyKernel w x) = Complex.log (w-(b : ℂ))-Complex.log (w-(a : ℂ)) := by
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => Complex.log (w-(x : ℂ))) (spectralCauchyKernel w x) x := by
    have hX := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    have hP : HasDerivAt (fun x : ℝ => w-(x : ℂ)) (-1 : ℂ) x := by
      simpa only [Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one] using hX.const_sub w
    have hSlit : w-(x : ℂ) ∈ Complex.slitPlane := Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne')
    have h := (Complex.hasDerivAt_log hSlit).comp x hP
    have he : (w-(x : ℂ))⁻¹*(-1) = spectralCauchyKernel w x := by
      rw [show w-(x : ℂ) = -((x : ℂ)-w) from (neg_sub _ _).symm,inv_neg]
      unfold spectralCauchyKernel
      ring
    rwa [he] at h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((continuous_spectralCauchyKernel hw).intervalIntegrable a b)

theorem norm_spectralCauchyKernel_le_inv_abs_re_sub {w : ℂ} {x : ℝ}
    (hx : x ≠ w.re) : ‖spectralCauchyKernel w x‖ ≤ |x-w.re|⁻¹ := by
  have h := Complex.abs_re_le_norm ((x : ℂ)-w)
  rw [Complex.sub_re,Complex.ofReal_re] at h
  rw [spectralCauchyKernel,norm_inv]
  exact inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr hx)) h

theorem norm_integral_spectralCauchyKernel_sq_symmetric_le
    {w : ℂ} (hw : 0 < w.im) {r : ℝ} (hr : 0 < r) :
    ‖∫ x in w.re-r..w.re+r, (spectralCauchyKernel w x)^2‖ ≤ 2/r := by
  rw [integral_spectralCauchyKernel_sq_eq_endpoints hw]
  refine (norm_sub_le _ _).trans ?_
  have ha := norm_spectralCauchyKernel_le_inv_abs_re_sub (w := w) (x := w.re-r)
    (by intro h; linarith only [h,hr])
  have hb := norm_spectralCauchyKernel_le_inv_abs_re_sub (w := w) (x := w.re+r)
    (by intro h; linarith only [h,hr])
  rw [show (w.re-r)-w.re = -r by ring,abs_neg,abs_of_pos hr] at ha
  rw [show (w.re+r)-w.re = r by ring,abs_of_pos hr] at hb
  calc
    _ ≤ r⁻¹+r⁻¹ := add_le_add ha hb
    _ = 2/r := by ring

theorem norm_integral_spectralCauchyKernel_symmetric_le_pi
    {w : ℂ} (hw : 0 < w.im) (r : ℝ) :
    ‖∫ x in w.re-r..w.re+r, spectralCauchyKernel w x‖ ≤ Real.pi := by
  let u := w-((w.re+r : ℝ):ℂ)
  let v := w-((w.re-r : ℝ):ℂ)
  let z := Complex.log u-Complex.log v
  have hNorm : ‖u‖=‖v‖ := by
    have hSq : ‖u‖^2=‖v‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply]
      simp only [u,v,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  have hRe : z.re = 0 := by
    change (Complex.log u-Complex.log v).re = 0
    rw [Complex.sub_re,Complex.log_re,Complex.log_re,hNorm,sub_self]
  have hu : 0 ≤ u.im := by
    simpa only [u,Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.le
  have hv : 0 ≤ v.im := by
    simpa only [v,Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.le
  have hAbs : |z.im| ≤ Real.pi := by
    change |(Complex.log u-Complex.log v).im| ≤ Real.pi
    rw [Complex.sub_im,Complex.log_im,Complex.log_im,abs_le]
    exact ⟨by linarith only [Complex.arg_nonneg_iff.mpr hu,Complex.arg_le_pi v],
      by linarith only [Complex.arg_nonneg_iff.mpr hv,Complex.arg_le_pi u]⟩
  have hPure : z = (z.im : ℂ)*Complex.I := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul,Complex.I_re,mul_zero,hRe]
    · simp only [Complex.im_ofReal_mul,Complex.I_im,mul_one]
  rw [integral_spectralCauchyKernel_eq_log_sub hw]
  change ‖z‖ ≤ Real.pi
  conv_lhs => rw [hPure,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact hAbs

/-- The first centered moment of the squared resolvent is uniformly bounded
through height zero by the Cauchy primitive and its two boundary terms. -/
theorem norm_integral_centered_mul_spectralCauchyKernel_sq_symmetric_le
    {w : ℂ} (hw : 0 < w.im) (r : ℝ) :
    ‖∫ x in w.re-r..w.re+r, ((x-w.re : ℝ):ℂ)*(spectralCauchyKernel w x)^2‖ ≤ Real.pi+2 := by
  let f := spectralCauchyKernel w
  let y := w-(w.re : ℂ)
  have hY : ‖y‖=w.im := by
    have he : y = (w.im : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [y,Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
    rw [he,norm_mul,Complex.norm_of_nonneg hw.le,Complex.norm_I,mul_one]
  have hPoint (x : ℝ) : ((x-w.re : ℝ):ℂ)*(f x)^2 = f x+y*(f x)^2 := by
    unfold f y spectralCauchyKernel
    push_cast
    field_simp [pole_sub_ne_zero_of_im_pos hw x]
    <;> ring
  have hC : Continuous f := continuous_spectralCauchyKernel hw
  change ‖∫ x in w.re-r..w.re+r, ((x-w.re : ℝ):ℂ)*(f x)^2‖ ≤ Real.pi+2
  simp_rw [hPoint]
  have hIntf := hC.intervalIntegrable (μ := volume) (w.re-r) (w.re+r)
  have hIntg : IntervalIntegrable (fun x => y*(f x)^2) volume (w.re-r) (w.re+r) :=
    ((hC.pow 2).const_mul y).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hIntf hIntg,intervalIntegral.integral_const_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_integral_spectralCauchyKernel_symmetric_le_pi hw r) ?_)
  rw [norm_mul,hY,integral_spectralCauchyKernel_sq_eq_endpoints hw]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw.le).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (norm_spectralCauchyKernel_le_inv_height hw _)
    (norm_spectralCauchyKernel_le_inv_height hw _)) hw.le).trans_eq
      (by field_simp [hw.ne']; ring)

end LevyProbe
