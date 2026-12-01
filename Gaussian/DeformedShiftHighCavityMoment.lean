module

public import Gaussian.DeformedShiftHighTraceProfile
public import Gaussian.ShiftCauchyAveragedDerivative
public import Gaussian.DeformedShiftNativeDerivativeBounds
import Gaussian.DeformedShiftPaddedResolvent

/-! Cauchy's integral on a half-height circle transfers the uniform
high-height Schur square mean to the true cavity response. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Matrix

namespace LevyProbe

private theorem measurable_normalizedMinorResolventTrace_curve {n : ℕ}
    (i : Fin n) {γ : ℝ → ℂ} (hγ : Measurable γ) (hNonreal : ∀ θ, (γ θ).im ≠ 0) :
    Measurable (fun p : UpperEntries n × ℝ =>
      normalizedMinorResolventTrace p.1 i (γ p.2).re (γ p.2).im) := by
  let P (w : UpperEntries n) := zeroSites w {i}
  let X (p : UpperEntries n × ℝ) (j : Fin n) := ((eigenvalue (P p.1) j : ℝ) : ℂ)
  have hX (j : Fin n) : Measurable (fun p => X p j) :=
    Complex.continuous_ofReal.measurable.comp (((measurable_eigenvalue j).comp
      (measurable_zeroSites {i})).comp measurable_fst)
  have hΓ : Measurable (fun p : UpperEntries n × ℝ => γ p.2) := hγ.comp measurable_snd
  have hK : Measurable (fun p => ((∑ j, (X p j-γ p.2)⁻¹)-(0-γ p.2)⁻¹)/(n : ℂ)) :=
    ((Finset.measurable_fun_sum _ fun j _ => ((hX j).sub hΓ).inv).sub
      ((measurable_const.sub hΓ).inv)).div_const _
  convert hK using 1
  funext p
  have hE := trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole p.1 i
    (γ p.2).re (hNonreal p.2)
  rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent] at hE
  change (∑ j, helfferScalarResolvent (eigenvalue (P p.1) j) (γ p.2).re (γ p.2).im) =
    (minorResolvent p.1 i (γ p.2).re (γ p.2).im).trace +
      helfferScalarResolvent 0 (γ p.2).re (γ p.2).im at hE
  have hSpec : (∑ j, (X p j-γ p.2)⁻¹) =
      (minorResolvent p.1 i (γ p.2).re (γ p.2).im).trace+(0-γ p.2)⁻¹ := by
    simpa only [X,helfferScalarResolvent,← sub_add_eq_sub_sub,Complex.re_add_im,Complex.ofReal_zero] using hE
  rw [hSpec,add_sub_cancel_right]
  rfl

/-- The actual high-height cavity square compares to the deterministic free
derivative with square mean `N^(-2)|η|^(-4)` and a logarithmic loss. -/
theorem eventually_integral_norm_sq_minorSquare_sub_freeDeriv_le_of_large_height
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (i : Fin n) (s : ℝ),
      0 < s → s ≤ min 1 (min h (h^2/4)) →
      ∀ z : ℂ, 2*h ≤ |z.im| →
        (∫ y, ‖normalizedMinorResolventSquareTraceComplex y i z-
          deriv (deformedFreeStieltjesComplex u s) z‖^2 ∂gaussianFrom u s) ≤
          C*(Real.log n)^8/((n : ℝ)^2*|z.im|^4) := by
  obtain ⟨K,hK,hLoc⟩ := eventually_integral_norm_sq_minorTrace_sub_freeStieltjesComplex_le_of_large_height hh
  refine ⟨16*K,by positivity,?_⟩
  filter_upwards [hLoc] with n hLoc
  intro u hu i s hs hsH z hz
  let μ := gaussianFrom u s
  let a := |z.im|
  let R := a/2
  let F (w : UpperEntries n) (v : ℂ) :=
    normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u s v
  let Q := (Real.log n)^8
  let _ : IsProbabilityMeasure μ := by
    rw [show μ = gaussianFrom u s from rfl,← map_gaussianFromStandardUpper]
    infer_instance
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := (by positivity : 0 < 2*h).trans_le hz
  have hR : 0 < R := half_pos ha
  have hHalf (v : ℂ) (hv : v ∈ closedBall z R) : a/2 ≤ |v.im| :=
    half_abs_im_le_of_mem_closedBall hv
  have hNonreal (v : ℂ) (hv : v ∈ closedBall z R) : v.im ≠ 0 :=
    abs_pos.mp ((half_pos ha).trans_le (hHalf v hv))
  have hF (w : UpperEntries n) : DiffContOnCl ℂ (F w) (ball z R) := by
    have hD : DifferentiableOn ℂ (F w) (closedBall z R) := by
      intro v hv
      exact ((hasDerivAt_normalizedMinorResolventTrace_complex w i (hNonreal v hv)).differentiableAt.sub
        (differentiableAt_deformedFreeStieltjesComplex hn u hs (hNonreal v hv))).differentiableWithinAt
    refine ⟨hD.mono ball_subset_closedBall,?_⟩
    rw [closure_ball z hR.ne']
    exact hD.continuousOn
  let γ := circleMap z R
  have hγ : Continuous γ := continuous_circleMap _ _
  have hγSpec (θ : ℝ) : γ θ ∈ closedBall z R :=
    sphere_subset_closedBall (circleMap_mem_sphere z hR.le θ)
  have hγm : Measurable (fun θ => deformedFreeStieltjesComplex u s (γ θ)) := by
    have hD : ContinuousOn (deformedFreeStieltjesComplex u s) (closedBall z R) := by
      intro v hv
      exact (differentiableAt_deformedFreeStieltjesComplex hn u hs (hNonreal v hv)).continuousAt.continuousWithinAt
    exact (hD.comp_continuous hγ hγSpec).measurable
  have hFm : Measurable (fun p : UpperEntries n × ℝ => F p.1 (circleMap z R p.2)) :=
    (measurable_normalizedMinorResolventTrace_curve i hγ.measurable (fun θ =>
      hNonreal _ (hγSpec θ))).sub (hγm.comp measurable_snd)
  have hCap (w : UpperEntries n) (v : ℂ) (hv : v ∈ sphere z R) : ‖F w v‖ ≤ 4/a := by
    have hvc := sphere_subset_closedBall hv
    have hNe := hNonreal v hvc
    have h := norm_sub_le (normalizedMinorResolventTrace w i v.re v.im) (deformedFreeStieltjesComplex u s v)
    refine h.trans ((add_le_add (norm_normalizedMinorResolventTrace_le_inv_abs_height w i v.re hNe)
      (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u hs.le hNe)).trans ?_)
    have hp := inv_anti₀ (half_pos ha) (hHalf v hvc)
    exact (add_le_add hp hp).trans_eq (by change R⁻¹+R⁻¹=4/a; unfold R; ring)
  have hPower (v : ℂ) (hv : v ∈ sphere z R) : (∫ w, ‖F w v‖^2 ∂μ) ≤ 4*K*Q/((n : ℝ)^2*a^2) := by
    have hA := hHalf v (sphere_subset_closedBall hv)
    have hhA : h ≤ a/2 := by dsimp only [a] at hz ⊢; linarith only [hz]
    have hvh : h ≤ |v.im| := hhA.trans hA
    refine (hLoc u hu i s hs hsH v hvh).trans ?_
    calc
      _ ≤ K*Q/((n : ℝ)^2*(a/2)^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos ha).le hA 2) (sq_nonneg _))
      _ = _ := by ring
  have hhMom := integral_norm_deriv_sq_le_of_circle_moment (μ := μ) hR hF hFm hCap hPower
  have hEq (w : UpperEntries n) :
      deriv (F w) z = normalizedMinorResolventSquareTraceComplex w i z-
        deriv (deformedFreeStieltjesComplex u s) z :=
    ((hasDerivAt_normalizedMinorResolventTrace_complex w i (abs_pos.mp ha)).sub
      (differentiableAt_deformedFreeStieltjesComplex hn u hs (abs_pos.mp ha)).hasDerivAt).deriv
  simp_rw [hEq] at hhMom
  exact hhMom.trans_eq (by unfold R; ring)

end LevyProbe
