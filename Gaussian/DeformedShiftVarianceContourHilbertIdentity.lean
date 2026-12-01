module

public import Gaussian.DeformedShiftVarianceContourHilbertKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! The regularized Hilbert term has the positive difference-energy sign. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

private theorem regularizedHilbertKernel_integral_slice {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Icc a b, deformedShiftVarianceContourHilbertEnergyKernel ε (x-y)) =
      deformedShiftVarianceContourHilbertKernel ε (x-b) -
        deformedShiftVarianceContourHilbertKernel ε (x-a) := by
  have hC : Continuous (fun y => deformedShiftVarianceContourHilbertEnergyKernel ε (x-y)) :=
    (continuous_deformedShiftVarianceContourHilbertEnergyKernel hε).comp
      (continuous_const.sub continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun y _ => hasDerivAt_deformedShiftVarianceContourHilbertKernel_second hε x y)
    (hC.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h
  exact h

private theorem regularizedHilbert_test_integral_slice {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Icc a b, deriv f y*deformedShiftVarianceContourHilbertKernel ε (x-y)) =
      f b*deformedShiftVarianceContourHilbertKernel ε (x-b) -
        f a*deformedShiftVarianceContourHilbertKernel ε (x-a) -
        ∫ y in Icc a b, f y*deformedShiftVarianceContourHilbertEnergyKernel ε (x-y) := by
  let K (y : ℝ) := deformedShiftVarianceContourHilbertKernel ε (x-y)
  let L (y : ℝ) := deformedShiftVarianceContourHilbertEnergyKernel ε (x-y)
  have hK : Continuous K := (continuous_deformedShiftVarianceContourHilbertKernel hε).comp
    (continuous_const.sub continuous_id)
  have hL : Continuous L := (continuous_deformedShiftVarianceContourHilbertEnergyKernel hε).comp
    (continuous_const.sub continuous_id)
  have hD : Continuous (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (0+1) f from hf)).2.2.continuous
  have h1 : Continuous (fun y => deriv f y*K y) := hD.mul hK
  have h2 : Continuous (fun y => f y*L y) := hf.continuous.mul hL
  have hJ : Continuous (fun y => deriv f y*K y+f y*L y) := h1.add h2
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun y _ => ((hf.differentiable one_ne_zero y).hasDerivAt).fun_mul
      (hasDerivAt_deformedShiftVarianceContourHilbertKernel_second hε x y))
    (hJ.intervalIntegrable a b)
  have hI1 : IntegrableOn (fun y => deriv f y*K y) (Icc a b) :=
    h1.continuousOn.integrableOn_compact isCompact_Icc
  have hI2 : IntegrableOn (fun y => f y*L y) (Icc a b) :=
    h2.continuousOn.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hI
  change (∫ y in Icc a b, deriv f y*K y+f y*L y) = f b*K b-f a*K a at hI
  rw [integral_add hI1 hI2] at hI
  exact eq_sub_of_add_eq hI

/-- Exact finite-interval identity for the regularized Hilbert term.
Both endpoint corrections are retained, including for nonzero plateaux. -/
theorem integral_integral_deformedShiftVarianceContourHilbert_eq_energy_add_boundary
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε)
    {a b : ℝ} (hab : a ≤ b) :
    let K := deformedShiftVarianceContourHilbertKernel ε
    let E := deformedShiftVarianceContourHilbertEnergyKernel ε
    (∫ x in Icc a b, f x*(∫ y in Icc a b, deriv f y*K (x-y))) =
      (1/2:ℝ)*(∫ x in Icc a b, ∫ y in Icc a b, (f x-f y)^2*E (x-y)) +
        ∫ x in Icc a b, f x*((f b-f x)*K (x-b)-(f a-f x)*K (x-a)) := by
  intro K E
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let A (p : ℝ × ℝ) := (f p.1)^2*E (p.1-p.2)
  let B (p : ℝ × ℝ) := (f p.2)^2*E (p.1-p.2)
  let C (p : ℝ × ℝ) := f p.1*f p.2*E (p.1-p.2)
  let D (p : ℝ × ℝ) := (f p.1-f p.2)^2*E (p.1-p.2)
  let G (x : ℝ) := f x*(f b*K (x-b)-f a*K (x-a))
  let H (x : ℝ) := f x*((f b-f x)*K (x-b)-(f a-f x)*K (x-a))
  have hK : Continuous K := continuous_deformedShiftVarianceContourHilbertKernel hε
  have hE : Continuous E := continuous_deformedShiftVarianceContourHilbertEnergyKernel hε
  have hfC := hf.continuous
  have hIntegrable (F : ℝ × ℝ → ℝ) (hF : Continuous F) : Integrable F (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hA : Integrable A (μ.prod μ) := hIntegrable A (by unfold A; fun_prop)
  have hB : Integrable B (μ.prod μ) := hIntegrable B (by unfold B; fun_prop)
  have hC : Integrable C (μ.prod μ) := hIntegrable C (by unfold C; fun_prop)
  have hD : Integrable D (μ.prod μ) := hIntegrable D (by unfold D; fun_prop)
  have hG : Integrable G μ := (show Continuous G by unfold G; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hSwap : (∫ p, B p ∂μ.prod μ) = ∫ p, A p ∂μ.prod μ := by
    have hEq (p : ℝ × ℝ) : B p = A p.swap := by
      unfold B A
      change f p.2^2*E (p.1-p.2) = f p.2^2*E (p.2-p.1)
      rw [show p.2-p.1 = -(p.1-p.2) by ring]
      simp only [E,deformedShiftVarianceContourHilbertEnergyKernel_neg]
    simp_rw [hEq]
    exact integral_prod_swap A
  have hAlg (p : ℝ × ℝ) : D p = A p+B p-2*C p := by unfold A B C D; ring
  have hSymm : (∫ p, D p ∂μ.prod μ) =
      2*(∫ p, A p ∂μ.prod μ)-2*(∫ p, C p ∂μ.prod μ) := by
    simp_rw [hAlg]
    have hAB : Integrable (fun p => A p+B p) (μ.prod μ) := hA.add hB
    have hCC : Integrable (fun p => 2*C p) (μ.prod μ) := hC.const_mul 2
    rw [integral_sub hAB hCC,integral_add hA hB,integral_const_mul,hSwap]
    ring
  have hFubA : (∫ p, A p ∂μ.prod μ) =
      ∫ x, (f x)^2*(K (x-b)-K (x-a)) ∂μ := by
    rw [integral_prod _ hA]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    have hSlice : (∫ y, E (x-y) ∂μ) = K (x-b)-K (x-a) :=
      regularizedHilbertKernel_integral_slice hε x hab
    change (∫ y, (f x)^2*E (x-y) ∂μ) = _
    rw [integral_const_mul,hSlice]
  have hIntegrableA : Integrable (fun x => (f x)^2*(K (x-b)-K (x-a))) μ :=
    (show Continuous (fun x => (f x)^2*(K (x-b)-K (x-a))) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  have hBoundary : (∫ x, H x ∂μ) = (∫ x, G x ∂μ)-(∫ p, A p ∂μ.prod μ) := by
    have hEq (x : ℝ) : H x = G x - (f x)^2*(K (x-b)-K (x-a)) := by unfold H G; ring
    simp_rw [hEq]
    rw [integral_sub hG hIntegrableA,hFubA]
  have hLeft : (∫ x in Icc a b, f x*(∫ y in Icc a b, deriv f y*K (x-y))) =
      (∫ x, G x ∂μ)-(∫ p, C p ∂μ.prod μ) := by
    have hEq (x : ℝ) : f x*(∫ y, deriv f y*K (x-y) ∂μ) =
        G x - ∫ y, C (x,y) ∂μ := by
      have hSlice : (∫ y, deriv f y*K (x-y) ∂μ) =
        f b*K (x-b)-f a*K (x-a)-(∫ y, f y*E (x-y) ∂μ) :=
        regularizedHilbert_test_integral_slice hf hε x hab
      rw [hSlice]
      unfold G C
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      ring
    change (∫ x, f x*(∫ y, deriv f y*K (x-y) ∂μ) ∂μ) = _
    simp_rw [hEq]
    rw [integral_sub hG hC.integral_prod_left,integral_prod _ hC]
  rw [hLeft]
  change _ = (1/2:ℝ)*(∫ x, ∫ y, D (x,y) ∂μ ∂μ) + ∫ x, H x ∂μ
  rw [← integral_prod _ hD,hSymm,hBoundary]
  ring

end LevyProbe
