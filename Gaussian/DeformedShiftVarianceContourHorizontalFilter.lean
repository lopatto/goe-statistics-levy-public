module

public import Gaussian.DeformedShiftVarianceContourBiDisk
public import Gaussian.DeformedShiftVarianceContourRectangleIBP

/-! The imaginary derivative part of the horizontal weight can be
transferred onto the kernel with its physical height kept explicit. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

theorem integral_Icc_helfferAlmostAnalytic_filter
    {g χ : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    (ha : g a=0) (hb : g b=0) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {v : ℂ | v.im ≠ 0}) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    (∫ x in Icc a b, helfferAlmostAnalytic g χ x y*F (z x)) =
      (χ y:ℂ)*(∫ x in Icc a b, (g x:ℂ)*(F (z x)-(y:ℂ)*Complex.I*deriv F (z x))) := by
  intro z
  let S := {v : ℂ | v.im ≠ 0}
  let G (x : ℝ) := (g x:ℂ)
  let D (x : ℝ) := Complex.ofReal (deriv g x)
  let U (x : ℝ) := F (z x)
  let V (x : ℝ) := deriv F (z x)
  let Y := (y:ℂ)*Complex.I
  let C := (χ y:ℂ)
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hz (x : ℝ) : z x ∈ S := by simpa [z,S,Complex.mul_im] using hy
  have hZ (x : ℝ) : HasDerivAt z (1:ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const ((y:ℂ)*Complex.I)
  have hUD (x : ℝ) : HasDerivAt U (V x) x := by
    have h := ((hF (z x) (hz x)).differentiableAt (hS.mem_nhds (hz x))).hasDerivAt
    simpa only [U,V,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using
      (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hZ x)
  have hGD (x : ℝ) : HasDerivAt G (D x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hg.differentiable (by norm_num) x).hasDerivAt)
  have hGC : Continuous G := Complex.continuous_ofReal.comp hg.continuous
  have hDC : Continuous D := Complex.continuous_ofReal.comp hg.continuous_deriv_one
  have hUC : Continuous U := continuous_iff_continuousAt.mpr fun x => (hUD x).continuousAt
  have hVC : Continuous V := (hF.analyticOnNhd hS).deriv.continuousOn.comp_continuous
    (continuous_iff_continuousAt.mpr fun x => (hZ x).continuousAt) hz
  have hG0 : G a=0 := by simp [G,ha]
  have hG1 : G b=0 := by simp [G,hb]
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=b)
    (fun x _ => hUD x) (fun x _ => hGD x) (hVC.intervalIntegrable a b) (hDC.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,hG0,hG1,mul_zero,mul_zero,sub_self,zero_sub] at hIBP
  have hK : (∫ x in Icc a b, D x*U x) = -(∫ x in Icc a b, G x*V x) := by
    simpa only [mul_comm] using hIBP
  have hGUi : IntegrableOn (fun x => G x*U x) (Icc a b) :=
    (hGC.mul hUC).continuousOn.integrableOn_compact isCompact_Icc
  have hDUi : IntegrableOn (fun x => D x*U x) (Icc a b) :=
    (hDC.mul hUC).continuousOn.integrableOn_compact isCompact_Icc
  have hGVi : IntegrableOn (fun x => G x*V x) (Icc a b) :=
    (hGC.mul hVC).continuousOn.integrableOn_compact isCompact_Icc
  have hL (x : ℝ) : helfferAlmostAnalytic g χ x y*F (z x) =
      C*(G x*U x+Y*(D x*U x)) := by
    unfold helfferAlmostAnalytic C G U Y D
    ring
  have hR (x : ℝ) : (g x:ℂ)*(F (z x)-(y:ℂ)*Complex.I*deriv F (z x)) =
      G x*U x-Y*(G x*V x) := by unfold G U Y V; ring
  simp_rw [hL,hR]
  rw [integral_const_mul,integral_add hGUi (hDUi.const_mul Y),
    integral_sub hGUi (hGVi.const_mul Y),integral_const_mul,integral_const_mul,hK]
  ring

end LevyProbe
