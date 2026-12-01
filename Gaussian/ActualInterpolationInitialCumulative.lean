module

public import Gaussian.ActualInterpolationPoissonUpper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The initial mixed full cumulative has the inverse-label chart in the bulk. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The actual initial mixed law has its exact full-left cumulative
increments, lower and upper density bounds, and the energy slope
on any central interval separated from exterior particles. -/
theorem interpolationReference_initial_cumulative_chart
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ transport : ℝ → ℝ} (hQ : Measurable transport)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    {t c C B₁ B₂ : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hψ : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧ DifferentiableAt ℝ (deriv (deriv ψ)) x ∧
      deriv ψ x ∈ Icc (c/(n : ℝ)) (C/(n : ℝ)) ∧
      |deriv (deriv ψ) x| ≤ B₁/((n : ℝ)^2*t) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/((n : ℝ)^3*t^2))
    {E r : ℝ} (hr : 0 < r) (hWindow : Icc (E-r) (E+r) ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ Icc (E-r) (E+r)) :
    let μ := (interpolationBaseLabelMeasure p lo hi).map transport
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q
    let F := fun e : ℝ => μ.real (Iic e)
    let J := Icc (E-r) (E+r)
    Monotone F ∧ ContinuousOn F J ∧ ContinuousOn ρ J ∧
    (∀ x ∈ J, ∀ y ∈ J, F y-F x = ∫ e in x..y, ρ e) ∧
    (∀ e ∈ J, ρ e ∈ Icc (1/C) (1/c)) ∧
    (∀ x ∈ J, ∀ y ∈ J, |ρ y-ρ x| ≤ ((B₁/c^3)/t)*|y-x|) := by
  intro μ hℝ q ρ F J
  let _ : IsProbabilityMeasure (interpolationBaseLabelMeasure p lo hi) :=
    isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  let _ : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.map_apply hQ MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hProfile (e : ℝ) (he : e ∈ J) :=
    centralLabelDensity_derivative_bounds hℝ hC hS hN ht hc hψ e (hWindow he)
  have hρC : ContinuousOn ρ J := fun e he =>
    (hProfile e he).2.1.continuousAt.continuousWithinAt
  have hPure (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) : 0 < deriv ψ x :=
    (div_pos hc hN).trans_le (hψ x hx).2.2.2.1.1
  have hForward (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) (hxy : x ≤ y) :
      F y-F x = ∫ e in x..y, ρ e := by
    have hSub : Ioc x y ⊆ J := fun e he => ⟨hx.1.trans he.1.le,he.2.trans hy.2⟩
    have hInt := integral_interpolationBaseLabelMeasure_map_eq_inverseDensity hp₀ hp₁ h.le
      hQ hC hS hSame (fun a ha => (hψ a ha).1.hasDerivAt) hPure
      measurableSet_Ioc (hSub.trans hWindow) (fun i hi he => hOuter i hi (hSub he))
      (f := fun _ => (1 : ℝ)) measurable_const
    have hI : μ.real (Ioc x y) = ∫ e in x..y, ρ e := by
      rw [intervalIntegral.integral_of_le hxy]
      change _ = ∫ e in Ioc x y, ρ e
      simpa only [integral_const,Measure.restrict_apply_univ,smul_eq_mul,mul_one,μ,Measure.real] using hInt
    have hDis : Disjoint (Iic x) (Ioc x y) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => hb.1.not_ge ha
    have hMeasure := measureReal_union (μ := μ) hDis measurableSet_Ioc
    rw [Iic_union_Ioc_eq_Iic hxy] at hMeasure
    change F y = F x+μ.real (Ioc x y) at hMeasure
    rw [← hI,hMeasure,add_sub_cancel_left]
  have hMass (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
      F y-F x = ∫ e in x..y, ρ e := by
    rcases le_total x y with hxy|hyx
    · exact hForward x hx y hy hxy
    · rw [← neg_sub (F x) (F y),hForward y hy x hx hyx,intervalIntegral.integral_symm y x]
  have hJ : E-r ≤ E+r := by linarith only [hr]
  have hFC : ContinuousOn F J := by
    have hIntegrable : IntegrableOn ρ (uIcc (E-r) (E+r)) volume := by
      rw [uIcc_of_le hJ]
      exact hρC.integrableOn_compact isCompact_Icc
    have hPrimitive := intervalIntegral.continuousOn_primitive_interval hIntegrable
    rw [uIcc_of_le hJ] at hPrimitive
    have hConst : ContinuousOn (fun _ : ℝ => F (E-r)) J := continuousOn_const
    refine (hPrimitive.add hConst).congr ?_
    intro x hx
    change F x = (∫ e in E-r..x, ρ e)+F (E-r)
    rw [← hMass _ (left_mem_Icc.mpr hJ) x hx]
    ring
  have hFMono : Monotone F := fun x y hxy =>
    measureReal_mono (Iic_subset_Iic.mpr hxy) (measure_ne_top μ _)
  refine ⟨hFMono,hFC,hρC,hMass,fun e he => (hProfile e he).1,?_⟩
  intro x hx y hy
  have hDer (e : ℝ) (he : e ∈ J) : HasDerivWithinAt ρ (deriv ρ e) J e :=
    (hProfile e he).2.1.hasDerivAt.hasDerivWithinAt
  have hBound (e : ℝ) (he : e ∈ J) : ‖deriv ρ e‖ ≤ (B₁/c^3)/t := by
    rw [Real.norm_eq_abs]
    exact ((hProfile e he).2.2.2.1).trans_eq (by ring)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hDer hBound hx hy

end LevyProbe
