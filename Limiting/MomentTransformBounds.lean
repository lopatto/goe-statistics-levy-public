module

public import Limiting.DampedMomentIntegral
public import Limiting.AngularMomentWeight
public import Limiting.StableRowPolarMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! The upper-height bound and positive-damping stability of `s` and `r`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The manuscript's scalar moment transform, whose input includes the fractional rate. -/
def scalarMomentTransform (β q : ℝ) (z x : ℂ) : ℂ :=
  (Real.Gamma q : ℂ)⁻¹ * dampedMomentIntegral β q (-Complex.I * z) x

theorem scalarMomentTransform_eq_laplaceMoment {β q : ℝ} (hβ : β < 1) (z x : ℂ) :
    scalarMomentTransform β q z x =
      (Real.Gamma q : ℂ)⁻¹ * laplaceMoment β (q - 1) z (x / (Real.Gamma (1 - β) : ℂ)) := by
  unfold scalarMomentTransform dampedMomentIntegral laplaceMoment
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hL : -(t : ℂ) * (-Complex.I * z) = Complex.I * (t : ℂ) * z := by ring
  have hF : -((t ^ β : ℝ) : ℂ) * x =
      -((Real.Gamma (1 - β) * t ^ β : ℝ) : ℂ) * (x / (Real.Gamma (1 - β) : ℂ)) := by
    rw [Complex.ofReal_mul]
    have hΓ : (Real.Gamma (1 - β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ]
  unfold dampedMomentKernel laplaceIntegrand
  rw [show -(t : ℂ) * (-Complex.I * z) - ((t ^ β : ℝ) : ℂ) * x =
    -(t : ℂ) * (-Complex.I * z) + (-((t ^ β : ℝ) : ℂ) * x) by ring,
    Complex.exp_add, hL, hF]
  rfl

private theorem re_negI_mul (z : ℂ) : (-Complex.I * z).re = z.im := by
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

theorem integrableOn_scalarMomentTransform_kernel {β q : ℝ} (hβ : 0 < β) (hq : 0 < q)
    {z x : ℂ} (hz : 0 ≤ z.im) (hx : 0 ≤ x.re) (hpos : 0 < z.im ∨ 0 < x.re) :
    IntegrableOn (dampedMomentKernel β q (-Complex.I * z) x) (Ioi 0) :=
  integrableOn_dampedMomentKernel hβ hq (by rwa [re_negI_mul]) hx (by rwa [re_negI_mul])

/-- The scalar part of `festimate11`, with its Gamma factor canceled. -/
theorem norm_scalarMomentTransform_le_height {β q : ℝ} (hq : 0 < q) {z x : ℂ}
    (hz : 0 < z.im) (hx : 0 ≤ x.re) : ‖scalarMomentTransform β q z x‖ ≤ z.im ^ (-q) := by
  have hΓ := Real.Gamma_pos_of_pos hq
  have h := norm_dampedMomentIntegral_le_linear (β := β) hq hz
    (h := -Complex.I * z) (by rw [re_negI_mul]) hx
  rw [scalarMomentTransform, norm_mul, norm_inv, Complex.norm_of_nonneg hΓ.le]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hΓ.le)).trans_eq ?_
  rw [mul_comm (z.im ^ (-q)), ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul]

/-- The scalar half of `functionalnearfg2` in the upper closed half-plane. -/
theorem norm_scalarMomentTransform_sub_le {β q a : ℝ} (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a)
    {z x y : ℂ} (hz : 0 ≤ z.im) (hx : a ≤ x.re) (hy : a ≤ y.re) :
    ‖scalarMomentTransform β q z x - scalarMomentTransform β q z y‖ ≤
      ((Real.Gamma q)⁻¹ * (∫ t in Ioi (0 : ℝ), t ^ (q + β - 1) *
        Real.exp (-(a * t ^ β)))) * ‖x - y‖ := by
  have hΓ := Real.Gamma_pos_of_pos hq
  have h := norm_dampedMomentIntegral_sub_le hβ hq ha (h := -Complex.I * z) (by rwa [re_negI_mul]) hx hy
  unfold scalarMomentTransform
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_of_nonneg hΓ.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hΓ.le)

theorem measurable_dampedMomentIntegral (β q : ℝ) :
    Measurable (fun v : ℂ × ℂ => dampedMomentIntegral β q v.1 v.2) :=
  ((measurable_dampedMomentKernel β q).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- The angular prefactor and weight are finite dimensional constants. -/
def angularMomentCoefficient (q : ℝ) : ℝ := 2 ^ (1 - q / 2) / Real.Gamma (q / 2) ^ 2

def angularMomentWeight (q θ : ℝ) : ℝ := Real.sin (2 * θ) ^ (q / 2 - 1)

private theorem angularMomentWeight_nonneg {q θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 ≤ angularMomentWeight q θ :=
  Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).le _

private theorem angularMomentCoefficient_pos {q : ℝ} (hq : 0 < q) : 0 < angularMomentCoefficient q := by
  unfold angularMomentCoefficient
  positivity

private theorem measurable_angularMomentWeight (q : ℝ) : Measurable (angularMomentWeight q) :=
  (measurable_rpow_const _).comp (by fun_prop)

private theorem spectralAngularDamping_re (z : ℂ) (θ : ℝ) :
    (angularPairing (-Complex.I * z) (Complex.exp (Complex.I * (θ : ℂ)))).re =
      z.im * (Real.cos θ + Real.sin θ) := by
  rw [angularPairing_re, re_negI_mul]
  simp [Complex.exp_re, Complex.exp_im]

private theorem one_le_cos_add_sin {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    1 ≤ Real.cos θ + Real.sin θ := by
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le
  apply (sq_le_sq₀ zero_le_one (add_nonneg hc hs)).mp
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hc hs]

private theorem im_le_spectralAngularDamping_re {z : ℂ} (hz : 0 ≤ z.im) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    z.im ≤ (angularPairing (-Complex.I * z) (Complex.exp (Complex.I * (θ : ℂ)))).re := by
  rw [spectralAngularDamping_re]
  exact le_mul_of_one_le_right hz (one_le_cos_add_sin hθ)

private theorem integrable_mul_angularMomentWeight_and_norm_le {q B : ℝ} (hq : 0 < q)
    {F : ℝ → ℂ} (hF : Measurable F) (hCap : ∀ θ ∈ Ioo 0 (Real.pi / 2), ‖F θ‖ ≤ B) :
    IntegrableOn (fun θ : ℝ => (angularMomentWeight q θ : ℂ) * F θ) (Ioo 0 (Real.pi / 2)) ∧
    ‖∫ θ in Ioo 0 (Real.pi / 2), (angularMomentWeight q θ : ℂ) * F θ‖ ≤
      (∫ θ in Ioo 0 (Real.pi / 2), angularMomentWeight q θ) * B := by
  have hw := integrableOn_angularMomentWeight hq
  change IntegrableOn (angularMomentWeight q) _ at hw
  have hBInt := hw.mul_const B
  have hM : Measurable (fun θ => (angularMomentWeight q θ : ℂ) * F θ) :=
    (Complex.measurable_ofReal.comp (measurable_angularMomentWeight q)).mul hF
  have hAE : ∀ᵐ θ ∂volume.restrict (Ioo 0 (Real.pi / 2)),
      ‖(angularMomentWeight q θ : ℂ) * F θ‖ ≤ angularMomentWeight q θ * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hW := angularMomentWeight_nonneg (q := q) hθ
    rw [norm_mul, Complex.norm_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left (hCap θ hθ) hW
  have hInt := hBInt.mono' hM.aestronglyMeasurable hAE
  refine ⟨hInt, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_mul_const]
  exact integral_mono_ae hInt.norm hBInt hAE

/-- The radial moment at one direction of the angular transform. -/
def angularMomentRadial (β q : ℝ) (z : ℂ) (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  dampedMomentIntegral β q (angularPairing (-Complex.I * z) (Complex.exp (Complex.I * (θ : ℂ))))
    (f (Complex.exp (Complex.I * (θ : ℂ))))

private theorem measurable_angularMomentRadial (β q : ℝ) (z : ℂ) {f : ℂ → ℂ}
    (hf : Measurable (fun θ : ℝ => f (Complex.exp (Complex.I * (θ : ℂ))))) :
    Measurable (angularMomentRadial β q z f) := by
  have h : Measurable (fun θ : ℝ => angularPairing (-Complex.I * z)
      (Complex.exp (Complex.I * (θ : ℂ)))) := by unfold angularPairing; fun_prop
  exact (measurable_dampedMomentIntegral β q).comp (h.prodMk hf)

private theorem angularAbsoluteMomentTransform_eq (β q : ℝ) (z : ℂ) (f : ℂ → ℂ) :
    angularAbsoluteMomentTransform β q z f =
      (angularMomentCoefficient q : ℂ) * ∫ θ in Ioo 0 (Real.pi / 2),
        (angularMomentWeight q θ : ℂ) * angularMomentRadial β q z f θ := rfl

/-- The angular part of `festimate11` at positive spectral height. -/
theorem norm_angularAbsoluteMomentTransform_le_height {β q : ℝ} (hq : 0 < q) {z : ℂ} (hz : 0 < z.im)
    {f : ℂ → ℂ} (hf : Measurable (fun θ : ℝ => f (Complex.exp (Complex.I * (θ : ℂ)))))
    (hF : ∀ θ ∈ Ioo 0 (Real.pi / 2), 0 ≤ (f (Complex.exp (Complex.I * (θ : ℂ)))).re) :
    ‖angularAbsoluteMomentTransform β q z f‖ ≤
      (angularMomentCoefficient q * (∫ θ in Ioo 0 (Real.pi / 2), angularMomentWeight q θ) *
        Real.Gamma q) * z.im ^ (-q) := by
  have hCap (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
      ‖angularMomentRadial β q z f θ‖ ≤ z.im ^ (-q) * Real.Gamma q :=
    norm_dampedMomentIntegral_le_linear hq hz (im_le_spectralAngularDamping_re hz.le hθ) (hF θ hθ)
  have h := (integrable_mul_angularMomentWeight_and_norm_le hq
    (measurable_angularMomentRadial β q z hf) hCap).2
  have hC := (angularMomentCoefficient_pos hq).le
  rw [angularAbsoluteMomentTransform_eq, norm_mul, Complex.norm_of_nonneg hC]
  exact (mul_le_mul_of_nonneg_left h hC).trans_eq (by ring)

/-- Both angular integrals converge when either the height or the angular exponent is positive. -/
theorem integrableOn_angularAbsoluteMomentTransform {β q a : ℝ} (hβ : 0 < β) (hq : 0 < q)
    {z : ℂ} (hz : 0 ≤ z.im) (ha : 0 ≤ a) (hpos : 0 < z.im ∨ 0 < a)
    {f : ℂ → ℂ} (hf : Measurable (fun θ : ℝ => f (Complex.exp (Complex.I * (θ : ℂ)))))
    (hF : ∀ θ ∈ Ioo 0 (Real.pi / 2), a ≤ (f (Complex.exp (Complex.I * (θ : ℂ)))).re) :
    IntegrableOn (fun θ : ℝ => (angularMomentWeight q θ : ℂ) * angularMomentRadial β q z f θ)
      (Ioo 0 (Real.pi / 2)) := by
  obtain ⟨B, hCap⟩ : ∃ B : ℝ,
      ∀ θ ∈ Ioo 0 (Real.pi / 2), ‖angularMomentRadial β q z f θ‖ ≤ B := by
    rcases hpos with hpos | hpos
    · refine ⟨z.im ^ (-q) * Real.Gamma q, ?_⟩
      intro θ hθ
      exact norm_dampedMomentIntegral_le_linear hq hpos
        (im_le_spectralAngularDamping_re hz hθ) (ha.trans (hF θ hθ))
    · refine ⟨∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(a * t ^ β)), ?_⟩
      intro θ hθ
      exact norm_dampedMomentIntegral_le_fractional hβ hq hpos
        (hz.trans (im_le_spectralAngularDamping_re hz hθ)) (hF θ hθ)
  exact (integrable_mul_angularMomentWeight_and_norm_le hq (measurable_angularMomentRadial β q z hf) hCap).1

/-- The angular half of `functionalnearfg2` with the uniform value-norm perturbation bound. -/
theorem norm_angularAbsoluteMomentTransform_sub_le {β q a D : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.im)
    {f g : ℂ → ℂ} (hf : Measurable (fun θ : ℝ => f (Complex.exp (Complex.I * (θ : ℂ)))))
    (hg : Measurable (fun θ : ℝ => g (Complex.exp (Complex.I * (θ : ℂ)))))
    (hF : ∀ θ ∈ Ioo 0 (Real.pi / 2), let u := Complex.exp (Complex.I * (θ : ℂ));
      a ≤ (f u).re ∧ a ≤ (g u).re ∧ ‖f u - g u‖ ≤ D) :
    ‖angularAbsoluteMomentTransform β q z f - angularAbsoluteMomentTransform β q z g‖ ≤
      (angularMomentCoefficient q * (∫ θ in Ioo 0 (Real.pi / 2), angularMomentWeight q θ) *
        (∫ t in Ioi (0 : ℝ), t ^ (q + β - 1) * Real.exp (-(a * t ^ β)))) * D := by
  let R := ∫ t in Ioi (0 : ℝ), t ^ (q + β - 1) * Real.exp (-(a * t ^ β))
  let F := angularMomentRadial β q z f
  let G := angularMomentRadial β q z g
  have hR : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  have hCap (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : ‖F θ - G θ‖ ≤ R * D := by
    obtain ⟨h₁, h₂, h₃⟩ := hF θ hθ
    exact (norm_dampedMomentIntegral_sub_le hβ hq ha
      (hz.trans (im_le_spectralAngularDamping_re hz hθ)) h₁ h₂).trans
      (mul_le_mul_of_nonneg_left h₃ hR)
  have hFI := integrableOn_angularAbsoluteMomentTransform hβ hq hz ha.le (Or.inr ha) hf
    (fun θ hθ => (hF θ hθ).1)
  have hGI := integrableOn_angularAbsoluteMomentTransform hβ hq hz ha.le (Or.inr ha) hg
    (fun θ hθ => (hF θ hθ).2.1)
  have hM : Measurable (fun θ => F θ - G θ) :=
    (measurable_angularMomentRadial β q z hf).sub (measurable_angularMomentRadial β q z hg)
  have h := (integrable_mul_angularMomentWeight_and_norm_le hq hM hCap).2
  have hC := (angularMomentCoefficient_pos hq).le
  rw [angularAbsoluteMomentTransform_eq, angularAbsoluteMomentTransform_eq, ← mul_sub,
    ← integral_sub hFI hGI, norm_mul, Complex.norm_of_nonneg hC]
  simp_rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left h hC).trans_eq (by unfold R; ring)

end LevyProbe
