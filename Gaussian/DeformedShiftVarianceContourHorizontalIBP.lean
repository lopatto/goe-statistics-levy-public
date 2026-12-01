module

public import Gaussian.ShiftHelfferGreen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The exact horizontal integration by parts for the LSY variance strips. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

private theorem hasDerivAt_complexify (x : ℝ) {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d x) :
    HasDerivAt (fun y => (f y : ℂ)) (d:ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

/-- Horizontal differentiation commutes with the explicit first-order
almost-analytic derivative used throughout the contour proof. -/
theorem hasDerivAt_helfferDbarTwice_horizontal {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (x y : ℝ) :
    HasDerivAt (fun u => helfferDbarTwice f χ u y)
      (helfferDbarTwice (deriv f) χ x y) x := by
  have h1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp h1).2.2
  have h0d := hasDerivAt_complexify x ((hf.differentiable (by norm_num) x).hasDerivAt)
  have h1d := hasDerivAt_complexify x ((h1.differentiable (by norm_num) x).hasDerivAt)
  have h2d := hasDerivAt_complexify x ((h2.differentiable (by norm_num) x).hasDerivAt)
  unfold helfferDbarTwice
  exact ((h2d.const_mul (Complex.I*(y:ℂ))).mul_const ((χ y:ℝ):ℂ)).fun_add
    (((h0d.fun_add (h1d.const_mul ((y:ℂ)*Complex.I))).const_mul Complex.I).mul_const
      ((deriv χ y:ℝ):ℂ))

/-- Integrate the holomorphic derivative on one horizontal slice and
retain both endpoint contributions exactly. -/
theorem integral_Icc_helfferDbarTwice_mul_deriv_holomorphic
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    (∫ x in Icc a b, helfferDbarTwice f χ x y * deriv F (z x)) =
      helfferDbarTwice f χ b y * F (z b) - helfferDbarTwice f χ a y * F (z a) -
        ∫ x in Icc a b, helfferDbarTwice (deriv f) χ x y * F (z x) := by
  intro z
  let S := {w : ℂ | w.im ≠ 0}
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hz (x : ℝ) : z x ∈ S := by simpa [S,z,Complex.mul_im] using hy
  have hZ (x : ℝ) : HasDerivAt z (1:ℂ) x :=
    (hasDerivAt_complexify x (hasDerivAt_id x)).add_const ((y:ℂ)*Complex.I)
  have hD (x : ℝ) : HasDerivAt (fun u => F (z u)) (deriv F (z x)) x := by
    have hd := ((hF (z x) (hz x)).differentiableAt (hS.mem_nhds (hz x))).hasDerivAt
    have h := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hZ x)
    simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  have hA : Continuous (fun x => helfferDbarTwice f χ x y) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_helfferDbarTwice_horizontal hf x y).continuousAt
  have hK : Continuous (fun x => F (z x)) := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hKd : Continuous (fun x => deriv F (z x)) :=
    (hF.analyticOnNhd hS).deriv.continuousOn.comp_continuous
      (continuous_iff_continuousAt.mpr fun x => (hZ x).continuousAt) hz
  have h1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp h1).2.2
  have h3 : Continuous (deriv (deriv (deriv f))) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) (deriv (deriv f)) from h2)).2.2.continuous
  have hAd : Continuous (fun x => helfferDbarTwice (deriv f) χ x y) := by
    have := h1.continuous
    have := h2.continuous
    unfold helfferDbarTwice
    fun_prop
  have hJ : Continuous (fun x => helfferDbarTwice (deriv f) χ x y * F (z x) +
      helfferDbarTwice f χ x y * deriv F (z x)) := (hAd.mul hK).add (hA.mul hKd)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => (hasDerivAt_helfferDbarTwice_horizontal hf x y).fun_mul (hD x))
    (hJ.intervalIntegrable a b)
  have hJ₁ : IntegrableOn (fun x => helfferDbarTwice (deriv f) χ x y * F (z x)) (Icc a b) :=
    (hAd.mul hK).continuousOn.integrableOn_compact isCompact_Icc
  have hJ₂ : IntegrableOn (fun x => helfferDbarTwice f χ x y * deriv F (z x)) (Icc a b) :=
    (hA.mul hKd).continuousOn.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,integral_add hJ₁ hJ₂] at hFTC
  linear_combination hFTC

end LevyProbe
