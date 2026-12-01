module

public import Gaussian.AffineSpectralMeasure
public import Gaussian.ComplexLogPositiveHeight
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of the imaginary log potential with respect to an affine starting law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The imaginary part of the logarithmic primitive is bounded at every
pole, so the primitive needs no logarithmic moment assumption. -/
def affineLogArgument {X : Type*} (base speed : X → ℝ) (a : ℝ) (w : ℂ) (x : X) : ℝ :=
  (Complex.log (w-(affineSpectralPosition base speed a x : ℂ))).im

theorem measurable_affineLogArgument {X : Type*} [MeasurableSpace X] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed) (a : ℝ) (w : ℂ) :
    Measurable (affineLogArgument base speed a w) :=
  Complex.continuous_im.measurable.comp (Complex.measurable_log.comp
    (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
      (measurable_affineSpectralPosition hBase hSpeed a))))

theorem integrable_affineLogArgument {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (a : ℝ) (w : ℂ) :
    Integrable (affineLogArgument base speed a w) μ := by
  refine Integrable.of_bound (measurable_affineLogArgument hBase hSpeed a w).aestronglyMeasurable
    Real.pi (ae_of_all _ fun x => ?_)
  rw [affineLogArgument,Real.norm_eq_abs,Complex.log_im]
  exact Complex.abs_arg_le_pi _

private theorem hasDerivWithinAt_affineLogArgument_point {X : Type*}
    (base speed : X → ℝ) (x : X) {w : ℝ → ℂ} {s : Set ℝ} {a : ℝ} {w' : ℂ}
    (hw : 0 < (w a).im) (hW : HasDerivWithinAt w w' s a) :
    HasDerivWithinAt (fun b => affineLogArgument base speed b (w b) x)
      (((speed x : ℂ)-w')*affineSpectralKernel base speed a (w a) x).im s a := by
  have hP : HasDerivWithinAt (fun b => (affineSpectralPosition base speed b x : ℂ))
      (speed x : ℂ) s a := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a
      (((hasDerivAt_id a).mul_const (speed x)).const_add (base x))
    simpa only [Function.comp_def, id_eq, one_mul, Complex.ofRealCLM_apply,
      affineSpectralPosition] using h.hasDerivWithinAt (s := s)
  have hSlit : w a-(affineSpectralPosition base speed a x : ℂ) ∈ Complex.slitPlane := by
    right
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'
  have hL := (Complex.hasDerivAt_log hSlit).comp_hasDerivWithinAt a (hW.sub hP)
  have hE : (w a-(affineSpectralPosition base speed a x : ℂ))⁻¹*(w'-(speed x : ℂ)) =
      ((speed x : ℂ)-w')*affineSpectralKernel base speed a (w a) x := by
    rw [show w a-(affineSpectralPosition base speed a x : ℂ) =
      -((affineSpectralPosition base speed a x : ℂ)-w a) from (neg_sub _ _).symm,inv_neg]
    unfold affineSpectralKernel spectralCauchyKernel
    ring
  rw [hE] at hL
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt a hL

/-- The moving log primitive differentiates under a finite label law.
Only the affine displacement and the positive internal height enter the bound. -/
theorem hasDerivWithinAt_integral_affineLogArgument {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {w : ℝ → ℂ} {s : Set ℝ} {a : ℝ} {w' : ℂ}
    (hw : 0 < (w a).im) (hW : HasDerivWithinAt w w' s a) :
    HasDerivWithinAt (fun b => ∫ x, affineLogArgument base speed b (w b) x ∂μ)
      (∫ x, (((speed x : ℂ)-w')*affineSpectralKernel base speed a (w a) x).im ∂μ) s a := by
  let F := fun b => affineLogArgument base speed b (w b)
  let l := 𝓝[s \ {a}] a
  let h := (w a).im/2
  let B := ‖w'‖+1
  have hPos : 0 < h := half_pos hw
  have hl : l ≤ 𝓝[s] a := nhdsWithin_mono _ sdiff_subset
  have hNear : ∀ᶠ b in l, h < (w b).im :=
    ((Complex.continuous_im.continuousAt.comp_continuousWithinAt
      hW.continuousWithinAt).eventually (lt_mem_nhds (half_lt_self hw))).filter_mono hl
  have hSlope : Tendsto (slope w a) l (𝓝 w') := hasDerivWithinAt_iff_tendsto_slope.mp hW
  have hB : ∀ᶠ b in l, ‖slope w a b‖ < B :=
    hSlope.norm (Iio_mem_nhds (show ‖w'‖ < B from lt_add_one _))
  have hBound : ∀ᶠ b in l, ∀ᵐ x ∂μ, ‖slope (fun c => F c x) a b‖ ≤ h⁻¹*(B+D) := by
    filter_upwards [hNear,hB,self_mem_nhdsWithin (s := s \ {a}) (a := a)]
      with b hb hbs hba
    apply hD.mono
    intro x hx
    let U := w b-(affineSpectralPosition base speed b x : ℂ)
    let V := w a-(affineSpectralPosition base speed a x : ℂ)
    have hU : h ≤ U.im := by simpa only [U,Complex.sub_im,Complex.ofReal_im,sub_zero] using hb.le
    have hV : h ≤ V.im := by simpa only [V,Complex.sub_im,Complex.ofReal_im,sub_zero] using (half_lt_self hw).le
    have hIm : |F b x-F a x| ≤ ‖Complex.log U-Complex.log V‖ := by
      simpa only [F,affineLogArgument,U,V,Complex.sub_im] using
        Complex.abs_im_le_norm (Complex.log U-Complex.log V)
    have hUV : U-V = (w b-w a)-((b-a : ℝ):ℂ)*(speed x:ℂ) := by
      unfold U V affineSpectralPosition
      push_cast
      ring
    have hShift : ‖U-V‖ ≤ ‖w b-w a‖+|b-a| *D := by
      rw [hUV]
      refine (norm_sub_le _ _).trans ?_
      apply add_le_add_right
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hE : |b-a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (show b ≠ a from hba.2))
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ |b-a|⁻¹*(h⁻¹*(‖w b-w a‖+|b-a| *D)) := mul_le_mul_of_nonneg_left
        (hIm.trans ((norm_complexLog_sub_le_of_im_ge hPos hU hV).trans
          (mul_le_mul_of_nonneg_left hShift (inv_nonneg.mpr hPos.le)))) (by positivity)
      _ = h⁻¹*(‖slope w a b‖+D) := by
        rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs]
        field_simp [hE,hPos.ne']
        <;> ring
      _ ≤ h⁻¹*(B+D) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hbs.le D) (inv_nonneg.mpr hPos.le)
  have hMeas : ∀ᶠ b in l, AEStronglyMeasurable (fun x => slope (fun c => F c x) a b) μ := by
    apply Eventually.of_forall
    intro b
    simp only [slope_def_module,smul_eq_mul]
    have hSub : Measurable (fun x => F b x-F a x) :=
      (measurable_affineLogArgument hBase hSpeed b (w b)).sub
        (measurable_affineLogArgument hBase hSpeed a (w a))
    exact (measurable_const.mul hSub).aestronglyMeasurable
  have hLim := tendsto_integral_filter_of_dominated_convergence (fun _ => h⁻¹*(B+D)) hMeas
    hBound (integrable_const _) (ae_of_all μ fun x =>
      hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_affineLogArgument_point
        base speed x hw hW))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hLim.congr'
  apply Eventually.of_forall
  intro b
  simp only [slope_def_module]
  rw [integral_smul, integral_sub (integrable_affineLogArgument μ hBase hSpeed b (w b))
    (integrable_affineLogArgument μ hBase hSpeed a (w a))]

end LevyProbe
