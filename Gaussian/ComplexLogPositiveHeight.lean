module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A positive-height logarithm estimate along complex line segments. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- In an upper half-plane with height at least (h), the principal logarithm
is Lipschitz with constant (1/h). -/
theorem norm_complexLog_sub_le_of_im_ge {u v : ℂ} {h : ℝ} (hh : 0 < h)
    (hu : h ≤ u.im) (hv : h ≤ v.im) :
    ‖Complex.log u-Complex.log v‖ ≤ h⁻¹*‖u-v‖ := by
  let g := fun r : ℝ => v+(r : ℂ)*(u-v)
  have hI (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : h ≤ (g r).im := by
    change h ≤ (v+(r : ℂ)*(u-v)).im
    rw [Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im]
    have hL := mul_nonneg hr.1 (sub_nonneg.mpr hu)
    have hR := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hv)
    nlinarith only [hL,hR]
  have hD (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r => Complex.log (g r)) ((g r)⁻¹*(u-v)) (Set.Icc 0 1) r := by
    have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)
    have hG : HasDerivAt g (u-v) r := by
      simpa only [g,Function.comp_apply,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (hC.mul_const (u-v)).const_add v
    have hSlit : g r ∈ Complex.slitPlane := Or.inr (hh.trans_le (hI r hr)).ne'
    exact ((Complex.hasDerivAt_log hSlit).comp r hG).hasDerivWithinAt
  have hBound (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      ‖(g r)⁻¹*(u-v)‖ ≤ h⁻¹*‖u-v‖ := by
    rw [norm_mul,norm_inv]
    apply mul_le_mul_of_nonneg_right (inv_anti₀ hh _) (norm_nonneg _)
    exact (hI r hr).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hBound
    (convex_Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have hOne : g 1 = u := by simp [g]
  have hZero : g 0 = v := by simp [g]
  simpa only [hOne,hZero,sub_zero,norm_one,mul_one] using h

end LevyProbe
