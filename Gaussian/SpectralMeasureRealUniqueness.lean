module

public import Gaussian.SpectralMeasureStability

/-! Uniqueness of the physical scalar solution with positive internal height,
including on the real external axis. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

private theorem spectralCauchyKernel_im_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    0 < (spectralCauchyKernel z x).im := by
  rw [spectralCauchyKernel_im]
  exact div_pos hz (sq_pos_of_pos (hz.trans_le (le_norm_pole_sub_of_im_pos hz x)))

/-- The real part of the mixed resolvent product is strictly less than the
arithmetic average of the two squared-modulus integrals. -/
theorem two_re_integral_spectralCauchyKernel_product_lt (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im) :
    2*(∫ x, spectralCauchyKernel w x*spectralCauchyKernel v x ∂μ).re <
      (spectralMeasureStieltjes μ w).im/w.im + (spectralMeasureStieltjes μ v).im/v.im := by
  let f := spectralCauchyKernel w
  let g := spectralCauchyKernel v
  let h := fun x => ‖f x‖^2+‖g x‖^2-2*(f x*g x).re
  have hProd : Integrable (fun x => f x*g x) μ :=
    integrable_spectralCauchyKernel_product μ hw hv
  have hNorm {z : ℂ} (hz : 0 < z.im) :
      Integrable (fun x => ‖spectralCauchyKernel z x‖^2) μ := by
    simpa only [← pow_two,norm_pow] using (integrable_spectralCauchyKernel_product μ hz hz).norm
  have hRe : Integrable (fun x => (f x*g x).re) μ := Complex.reCLM.integrable_comp hProd
  have hI : Integrable h μ := ((hNorm hw).add (hNorm hv)).sub (hRe.const_mul _)
  have hPos (x : ℝ) : 0 < h x := by
    have hIm : 0 < (f x).im+(g x).im :=
      add_pos (spectralCauchyKernel_im_pos hw x) (spectralCauchyKernel_im_pos hv x)
    have he : h x = ((f x).re-(g x).re)^2+((f x).im+(g x).im)^2 := by
      unfold h
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply,Complex.mul_re]
      ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hIm)
  have hSupport : Function.support h = univ := by
    ext x
    simp only [Function.mem_support,Set.mem_univ,iff_true]
    exact (hPos x).ne'
  have hInt : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hI,hSupport,measure_univ]
    norm_num
  have hR := integral_re hProd
  change (∫ x, (f x*g x).re ∂μ) = (∫ x, f x*g x ∂μ).re at hR
  have hSum : Integrable (fun x => ‖f x‖^2+‖g x‖^2) μ := (hNorm hw).add (hNorm hv)
  unfold h at hInt
  rw [integral_sub hSum (hRe.const_mul _), integral_const_mul, hR] at hInt
  unfold f g at hInt
  rw [integral_add (hNorm hw) (hNorm hv), integral_norm_spectralCauchyKernel_sq μ hw,
    integral_norm_spectralCauchyKernel_sq μ hv] at hInt
  exact sub_pos.mp hInt

/-- There is at most one upper-half-plane solution for a nonnegative
external height, even when the external argument lies on the real axis. -/
theorem subordination_eq_of_positive_internal_height (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z m u : ℂ} {t : ℝ} (hη : 0 ≤ z.im) (ht : 0 < t) (hm : 0 < m.im) (hu : 0 < u.im)
    (hM : spectralMeasureStieltjes μ (z+(t : ℂ)*m) = m)
    (hU : spectralMeasureStieltjes μ (z+(t : ℂ)*u) = u) : m = u := by
  let w := z+(t : ℂ)*m
  let v := z+(t : ℂ)*u
  have hW : w.im = z.im+t*m.im := by simp [w,Complex.add_im,Complex.im_ofReal_mul]
  have hV : v.im = z.im+t*u.im := by simp [v,Complex.add_im,Complex.im_ofReal_mul]
  have hw : 0 < w.im := by rw [hW]; exact add_pos_of_nonneg_of_pos hη (mul_pos ht hm)
  have hv : 0 < v.im := by rw [hV]; exact add_pos_of_nonneg_of_pos hη (mul_pos ht hu)
  let J := ∫ x, spectralCauchyKernel w x*spectralCauchyKernel v x ∂μ
  have hJ := two_re_integral_spectralCauchyKernel_product_lt μ hw hv
  change 2*J.re < (spectralMeasureStieltjes μ w).im/w.im +
    (spectralMeasureStieltjes μ v).im/v.im at hJ
  change spectralMeasureStieltjes μ w = m at hM
  change spectralMeasureStieltjes μ v = u at hU
  rw [hM,hU] at hJ
  have hMle : m.im/w.im ≤ t⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hw ht, hW]
    linarith only [hη]
  have hUle : u.im/v.im ≤ t⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hv ht, hV]
    linarith only [hη]
  by_contra he
  have hDiff := spectralMeasureStieltjes_sub_eq_mul_integral_product μ hw hv
  rw [hM,hU] at hDiff
  change m-u = (w-v)*J at hDiff
  have hWV : w-v = (m-u)*(t : ℂ) := by unfold w v; ring
  rw [hWV,mul_assoc] at hDiff
  have hDen : ((t : ℂ)*J) = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    exact hDiff.symm.trans (mul_one _).symm
  have hRe := congrArg Complex.re hDen
  rw [Complex.re_ofReal_mul,Complex.one_re] at hRe
  have hUpper := (mul_lt_mul_of_pos_left hJ ht).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add hMle hUle) ht.le)
  have hInv : t*(t⁻¹+t⁻¹)=2 := by field_simp [ht.ne']; ring
  rw [hInv,show t*(2*J.re) = 2 from by linear_combination 2*hRe] at hUpper
  exact (lt_irrefl _ hUpper)

/-- The already-defined physical branch selects any positive-internal-height
solution at nonnegative external height, including at height zero. -/
theorem freeSpectralMeasureStieltjes_eq_of_positive_solution (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} {z m : ℂ} (ht : 0 < t) (hη : 0 ≤ z.im)
    (hm : 0 < m.im) (hM : spectralMeasureStieltjes μ (z+(t : ℂ)*m) = m) :
    freeSpectralMeasureStieltjes μ t z = m := by
  have hU : ∃! u : ℂ, 0 < u.im ∧ spectralMeasureStieltjes μ (z+(t : ℂ)*u)=u := by
    refine ⟨m,⟨hm,hM⟩,?_⟩
    exact fun u hu => subordination_eq_of_positive_internal_height μ hη ht hu.1 hm hu.2 hM
  unfold freeSpectralMeasureStieltjes
  rw [dite_eq_left hU]
  exact hU.unique (Classical.choose_spec hU.exists) ⟨hm,hM⟩

end LevyProbe
