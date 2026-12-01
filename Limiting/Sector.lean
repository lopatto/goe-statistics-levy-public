module

public import CanonicalDefinitions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The sector and scalar Laplace integrals from the manuscript's definition `psi`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `psi`: a moment of the common Laplace integrand. -/
def laplaceMoment (p r : ℝ) (z w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t

theorem phi_eq_laplaceMoment (α : ℝ) (z w : ℂ) :
    phi α z w = laplaceMoment (α / 2) (α / 2 - 1) z w / (Real.Gamma (α / 2) : ℂ) := rfl

theorem psi_eq_laplaceMoment (α : ℝ) (z w : ℂ) :
    psi α z w = laplaceMoment (α / 2) 0 z w := by
  simp [psi, laplaceMoment]

/-- `psi`: the norm of the common Laplace integrand. -/
theorem norm_laplaceIntegrand (p : ℝ) (z w : ℂ) (t : ℝ) :
    ‖laplaceIntegrand p z w t‖ =
      Real.exp (-(z.im * t) - w.re * (Real.Gamma (1 - p) * (t ^ p))) := by
  rw [laplaceIntegrand, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem norm_momentIntegrand {p r t : ℝ} (ht : 0 ≤ t) (z w : ℂ) :
    ‖((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t‖ =
      (t ^ r) *
        Real.exp (-(z.im * t) - w.re * (Real.Gamma (1 - p) * (t ^ p))) := by
  rw [norm_mul, norm_laplaceIntegrand, Complex.norm_of_nonneg (Real.rpow_nonneg ht _)]

/-- The positive-axis powers used in the Laplace integrals are Borel measurable. -/
theorem measurable_rpow_const (r : ℝ) : Measurable (fun t : ℝ => t ^ r) := by
  apply measurable_of_countable_not_continuousAt
  refine (Set.countable_singleton (0 : ℝ)).mono ?_
  intro t ht
  by_contra h
  exact ht (Real.continuousAt_rpow_const t r (Or.inl h))

attribute [local fun_prop] measurable_rpow_const

private theorem measurable_momentIntegrand (p r : ℝ) (z w : ℂ) :
    Measurable (fun t : ℝ => ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t) := by
  change Measurable (fun t : ℝ => ((t ^ r : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (t : ℂ) * z) *
      Complex.exp (-(Real.Gamma (1 - p) * t ^ p : ℝ) * w)))
  fun_prop

private theorem integrableOn_momentBound {p r a b : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hpos : 0 < a ∨ 0 < b) :
    IntegrableOn (fun t : ℝ =>
      (t ^ r) * Real.exp (-(a * t) - b * (Real.Gamma (1 - p) * (t ^ p))))
        (Ioi (0 : ℝ)) := by
  have hΓ : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hmeas : Measurable (fun t : ℝ =>
      (t ^ r) * Real.exp (-(a * t) - b * (Real.Gamma (1 - p) * (t ^ p)))) := by
    fun_prop
  rcases hpos with h | h
  · have hdom := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) hr zero_lt_one h
    simp only [Real.rpow_one] at hdom
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    have htp := Real.rpow_nonneg ht₀ p
    have htr := Real.rpow_nonneg ht₀ r
    rw [Real.norm_of_nonneg (mul_nonneg htr (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ htr
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact sub_le_self _ (mul_nonneg hb (mul_nonneg hΓ.le htp))
  · have hdom := integrableOn_rpow_mul_exp_neg_mul_rpow hr hp (mul_pos h hΓ)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    have htr := Real.rpow_nonneg ht₀ r
    rw [Real.norm_of_nonneg (mul_nonneg htr (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ htr
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← mul_assoc b]
    linarith [mul_nonneg ha ht₀]

/-- `psi`: both Laplace moments converge under upper-half-plane damping or a strictly
positive real part of the moment variable. -/
theorem integrableOn_laplaceMoment {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : -1 < r)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.re) (hpos : 0 < z.im ∨ 0 < w.re) :
    IntegrableOn (fun t : ℝ => ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t)
      (Ioi (0 : ℝ)) := by
  refine (integrableOn_momentBound hp hp₁ hr hz hw hpos).mono'
    (measurable_momentIntegrand p r z w).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
    (norm_momentIntegrand (mem_Ioi.mp ht).le z w).le

private theorem norm_momentIntegrand_le {p r t a b : ℝ} (hp₁ : p < 1) (ht : 0 ≤ t)
    {z w : ℂ} (hz : a ≤ z.im) (hw : b ≤ w.re) :
    ‖((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z w t‖ ≤
      (t ^ r) * Real.exp (-(a * t) - b * (Real.Gamma (1 - p) * (t ^ p))) := by
  rw [norm_momentIntegrand ht]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
  apply Real.exp_le_exp.mpr
  have hΓ : 0 ≤ Real.Gamma (1 - p) := (Real.Gamma_pos_of_pos (by linarith)).le
  exact sub_le_sub (neg_le_neg (mul_le_mul_of_nonneg_right hz ht))
    (mul_le_mul_of_nonneg_right hw (mul_nonneg hΓ (Real.rpow_nonneg ht _)))

/-- `psi`: locally uniform damping makes each moment continuous jointly in its two
complex arguments, including at zero spectral height when the real-part damping is positive. -/
theorem continuousOn_laplaceMoment {p r a b : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hpos : 0 < a ∨ 0 < b) :
    ContinuousOn (fun v : ℂ × ℂ => laplaceMoment p r v.1 v.2)
      {v | a ≤ v.1.im ∧ b ≤ v.2.re} := by
  unfold laplaceMoment
  refine continuousOn_of_dominated
    (fun v _ => (measurable_momentIntegrand p r v.1 v.2).aestronglyMeasurable)
    (fun v hv => ?_) (integrableOn_momentBound hp hp₁ hr ha hb hpos) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      norm_momentIntegrand_le hp₁ (mem_Ioi.mp ht).le hv.1 hv.2
  · refine Eventually.of_forall fun t => Continuous.continuousOn ?_
    unfold laplaceIntegrand
    fun_prop

/-- `psi`: the closed sector lies in the closed right half-plane. -/
theorem sector_re_nonneg {p : ℝ} (hp : p ≤ 1) {w : ℂ} (hw : sector p w) :
    0 ≤ w.re := by
  obtain ⟨r, θ, hr, hθ, rfl⟩ := hw
  have hθ' : |θ| ≤ Real.pi / 2 := hθ.trans (by nlinarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ')
  simpa [Complex.mul_re, Complex.exp_re, Complex.I_mul_re, Complex.I_mul_im]
    using mul_nonneg hr hcos

/-- `psi`: differentiation in the moment variable, including zero spectral height
when the moment variable supplies positive damping. -/
theorem hasDerivAt_laplaceMoment_w_of_nonneg {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.re) :
    HasDerivAt (laplaceMoment p r z)
      (-(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (r + p) z w) w := by
  let c := Real.Gamma (1 - p)
  let f (v : ℂ) (t : ℝ) : ℂ := ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p z v t
  let f' (v : ℂ) (t : ℝ) : ℂ := -(c : ℂ) *
    (((t ^ (r + p) : ℝ) : ℂ) * laplaceIntegrand p z v t)
  let b := w.re / 2
  have hbp : 0 < b := by dsimp [b]; linarith
  let bound (t : ℝ) := c * (t ^ (r + p) * Real.exp (-(z.im * t) - b * (c * t ^ p)))
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hs : {v : ℂ | b < v.re} ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show b < w.re by dsimp [b]; linarith)
  have hb : IntegrableOn bound (Ioi (0 : ℝ)) :=
    (integrableOn_momentBound hp hp₁ (r := r + p)
      (a := z.im) (b := b) (by linarith) hz hbp.le (Or.inr hbp)).const_mul c
  have hdiff (t : ℝ) (ht : 0 < t) (v : ℂ) : HasDerivAt (fun u => f u t) (f' v t) v := by
    have h := ((hasDerivAt_id v).const_mul (-(c * t ^ p : ℝ) : ℂ)).cexp.const_mul
      (((t ^ r : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * z))
    convert h using 1
    · ext u
      simp [f, laplaceIntegrand, c, mul_assoc]
    · simp only [f', laplaceIntegrand, Real.rpow_add ht, Complex.ofReal_mul]
      simp [c]
      ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {v : ℂ | b < v.re})
    (F := f) (F' := f') (bound := bound) hs
    (Eventually.of_forall fun v => (measurable_momentIntegrand p r z v).aestronglyMeasurable)
    (integrableOn_laplaceMoment hp hp₁ hr hz hw.le (Or.inr hw))
    (((measurable_momentIntegrand p (r + p) z w).const_mul (-(c : ℂ))).aestronglyMeasurable)
    ?_ hb ?_).2
  · have heq : (∫ t in Ioi (0 : ℝ), f' w t) =
        -(c : ℂ) * laplaceMoment p (r + p) z w := by
      change (∫ t in Ioi (0 : ℝ),
        -(c : ℂ) * (((t ^ (r + p) : ℝ) : ℂ) * laplaceIntegrand p z w t)) = _
      rw [integral_const_mul, laplaceMoment]
    rw [heq] at h
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
    rw [show ‖f' v t‖ = c * ‖((t ^ (r + p) : ℝ) : ℂ) * laplaceIntegrand p z v t‖ by
      change ‖-(c : ℂ) * (((t ^ (r + p) : ℝ) : ℂ) * laplaceIntegrand p z v t)‖ = _
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg hc.le]]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact norm_momentIntegrand_le (r := r + p) hp₁ (mem_Ioi.mp ht).le
      (z := z) (w := v) (a := z.im) (b := b) le_rfl hv.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v _
    exact hdiff t (mem_Ioi.mp ht) v

/-- `psi`: the derivative at positive spectral height. -/
theorem hasDerivAt_laplaceMoment_w {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.re) :
    HasDerivAt (laplaceMoment p r z)
      (-(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (r + p) z w) w :=
  hasDerivAt_laplaceMoment_w_of_nonneg hp hp₁ hr hz.le hw

/-- Differentiation in the spectral argument on the upper half-plane adds one radial power. -/
theorem hasDerivAt_laplaceMoment_z {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hr : -1 < r)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.re) :
    HasDerivAt (fun u => laplaceMoment p r u w)
      (Complex.I * laplaceMoment p (r + 1) z w) z := by
  let f (v : ℂ) (t : ℝ) := ((t ^ r : ℝ) : ℂ) * laplaceIntegrand p v w t
  let f' (v : ℂ) (t : ℝ) := Complex.I *
    (((t ^ (r + 1) : ℝ) : ℂ) * laplaceIntegrand p v w t)
  let a := z.im / 2
  have ha : 0 < a := half_pos hz
  let bound (t : ℝ) := t ^ (r + 1) *
    Real.exp (-(a * t) - w.re * (Real.Gamma (1 - p) * t ^ p))
  have hs : {v : ℂ | a < v.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show a < z.im by dsimp [a]; linarith)
  have hB : IntegrableOn bound (Ioi (0 : ℝ)) :=
    integrableOn_momentBound hp hp₁ (by linarith) ha.le hw (.inl ha)
  have hdiff (t : ℝ) (ht : 0 < t) (v : ℂ) : HasDerivAt (fun u => f u t) (f' v t) v := by
    have h := (((hasDerivAt_id v).const_mul (Complex.I * (t : ℂ))).cexp.mul_const
      (Complex.exp (-(Real.Gamma (1 - p) * t ^ p : ℝ) * w))).const_mul ((t ^ r : ℝ) : ℂ)
    convert h using 1
    · ext u
      simp [f, laplaceIntegrand]
    · let e := Complex.exp (-(Real.Gamma (1 - p) * t ^ p : ℝ) * w)
      let g := Complex.exp (Complex.I * (t : ℂ) * v)
      change Complex.I * (((t ^ (r + 1) : ℝ) : ℂ) * (g * e)) =
        ((t ^ r : ℝ) : ℂ) * (g * ((Complex.I * (t : ℂ)) * 1) * e)
      rw [Real.rpow_add ht, Real.rpow_one, Complex.ofReal_mul]
      ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {v : ℂ | a < v.im})
    (F := f) (F' := f') (bound := bound) hs
    (Eventually.of_forall fun v => (measurable_momentIntegrand p r v w).aestronglyMeasurable)
    (integrableOn_laplaceMoment hp hp₁ hr hz.le hw (.inl hz))
    (((measurable_momentIntegrand p (r + 1) z w).const_mul Complex.I).aestronglyMeasurable)
    ?_ hB ?_).2
  · have heq : (∫ t in Ioi (0 : ℝ), f' z t) =
        Complex.I * laplaceMoment p (r + 1) z w := by
      change (∫ t in Ioi (0 : ℝ),
        Complex.I * (((t ^ (r + 1) : ℝ) : ℂ) * laplaceIntegrand p z w t)) = _
      rw [integral_const_mul, laplaceMoment]
    rw [heq] at h
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
    change ‖Complex.I * (((t ^ (r + 1) : ℝ) : ℂ) * laplaceIntegrand p v w t)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_momentIntegrand_le (r := r + 1) hp₁ (mem_Ioi.mp ht).le
      (z := v) (w := w) (a := a) (b := w.re) hv.le le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v _
    exact hdiff t (mem_Ioi.mp ht) v

/-- `psi`: the derivative of the fractional transform up to zero spectral height. -/
theorem hasDerivAt_phi_of_nonneg {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.re) :
    HasDerivAt (phi α z)
      (-(Real.Gamma (1 - α / 2) : ℂ) *
        laplaceMoment (α / 2) (α / 2 - 1 + α / 2) z w / (Real.Gamma (α / 2) : ℂ)) w := by
  change HasDerivAt
    (fun u => laplaceMoment (α / 2) (α / 2 - 1) z u / (Real.Gamma (α / 2) : ℂ)) _ w
  exact (hasDerivAt_laplaceMoment_w_of_nonneg (p := α / 2) (r := α / 2 - 1)
    (by linarith) (by linarith) (by linarith) hz hw).div_const _

/-- `psi`: the fractional-moment map is holomorphic on the open right half-plane
at each spectral point of positive imaginary part. -/
theorem differentiableAt_phi {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.re) :
    DifferentiableAt ℂ (phi α z) w := by
  exact (hasDerivAt_phi_of_nonneg hα hα₂ hz.le hw).differentiableAt

/-- `psi`: continuity on the closed right half-plane at positive height. -/
theorem continuousOn_phi {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (phi α z) {w | 0 ≤ w.re} := by
  change ContinuousOn (fun u =>
    laplaceMoment (α / 2) (α / 2 - 1) z u / (Real.Gamma (α / 2) : ℂ)) _
  refine ContinuousOn.div_const ?_ _
  exact (continuousOn_laplaceMoment (p := α / 2) (r := α / 2 - 1) (a := z.im) (b := 0)
    (by linarith) (by linarith) (by linarith) hz.le le_rfl (Or.inl hz)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨le_rfl, hw⟩)

/-- `psi`: the quantitative radius used in the fixed-point argument. -/
theorem norm_phi_le {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 ≤ w.re) : ‖phi α z w‖ ≤ z.im ^ (-(α / 2)) := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hΓ : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  change ‖laplaceMoment p (p - 1) z w / (Real.Gamma p : ℂ)‖ ≤ z.im ^ (-p)
  rw [norm_div, Complex.norm_of_nonneg hΓ.le, div_le_iff₀ hΓ]
  unfold laplaceMoment
  have hbound : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(z.im * t)))
      (Ioi (0 : ℝ)) := by
    simpa using integrableOn_momentBound hp hp₁ (r := p - 1) (a := z.im) (b := 0)
      (by linarith) hz.le le_rfl (Or.inl hz)
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(z.im * t)) := by
      apply norm_integral_le_of_norm_le hbound
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [zero_mul, sub_zero] using
        norm_momentIntegrand_le (r := p - 1) hp₁ (mem_Ioi.mp ht).le
          (z := z) (w := w) (a := z.im) (b := 0) le_rfl hw
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hz, one_div,
        Real.inv_rpow hz.le, Real.rpow_neg hz.le]

end LevyProbe
