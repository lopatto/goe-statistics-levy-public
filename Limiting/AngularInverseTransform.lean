module

public import Limiting.AbsoluteMomentTransform
public import Limiting.FractionalLaplaceIncrement
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-! The compensated Laplace transform of a paired inverse power. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

theorem angularPairing_norm_le {d u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    ‖angularPairing d u‖ ≤ ‖d‖ * (u.re + u.im) := by
  unfold angularPairing
  have h := norm_add_le (d * (u.re : ℂ)) (conj d * (u.im : ℂ))
  rwa [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hu,
    Complex.norm_of_nonneg hu', ← mul_add] at h

theorem angularPairing_add_right (d u v : ℂ) :
    angularPairing d (u + v) = angularPairing d u + angularPairing d v := by
  simp only [angularPairing, Complex.add_re, Complex.add_im, Complex.ofReal_add]
  ring

/-- The reflected argument for the inverse-angle formula. -/
def reflectAngle (u : ℂ) : ℂ := Complex.I * conj u

@[simp] theorem reflectAngle_re (u : ℂ) : (reflectAngle u).re = u.im := by
  simp [reflectAngle]

@[simp] theorem reflectAngle_im (u : ℂ) : (reflectAngle u).im = u.re := by
  simp [reflectAngle]

private theorem angularPairing_inv_cpow {d : ℂ} (hd : 0 < d.re) (u : ℂ) (p : ℝ) :
    angularPairing d⁻¹ u ^ (p : ℂ) =
      ((‖d‖ ^ (-2 * p) : ℝ) : ℂ) * angularPairing d (reflectAngle u) ^ (p : ℂ) := by
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hd)
  rw [angularPairing_inv, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
    cpow_nonneg_real_mul (inv_nonneg.mpr (Complex.normSq_nonneg d)),
    ← Real.rpow_neg_one, ← Real.rpow_mul (Complex.normSq_nonneg d),
    Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  congr 2
  norm_num

/-- The Gamma weights in the first two variables and the compensated increment in the third. -/
def angularInverseKernel (p : ℝ) (d u : ℂ) (v : (ℝ × ℝ) × ℝ) : ℂ :=
  (((v.1.1 ^ (p - 1) * v.1.2 ^ (p - 1) * v.2 ^ (-1 - p) : ℝ)) : ℂ) *
    Complex.exp (-(angularPairing d ⟨v.1.1, v.1.2⟩)) *
      (1 - Complex.exp (-(angularPairing d (reflectAngle u) * (v.2 : ℂ))))

private def gammaKernel (p : ℝ) (d : ℂ) (t : ℝ) : ℂ :=
  ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-(d * (t : ℂ)))

private def incrementKernel (p : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(a * (t : ℂ))))

private theorem angularInverseKernel_factor (p : ℝ) (d u : ℂ) (v : (ℝ × ℝ) × ℝ) :
    angularInverseKernel p d u v = (gammaKernel p d v.1.1 * gammaKernel p (conj d) v.1.2) *
      incrementKernel p (angularPairing d (reflectAngle u)) v.2 := by
  unfold angularInverseKernel gammaKernel incrementKernel angularPairing
  simp only [Complex.ofReal_mul, neg_add, Complex.exp_add]
  ring

private theorem integrable_gammaKernel {p : ℝ} (hp : 0 < p) {d : ℂ} (hd : 0 < d.re) :
    IntegrableOn (gammaKernel p d) (Ioi 0) := by
  have h := Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi
    (s := (p : ℂ)) (w := d) (by simpa using hp) hd
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpc : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
  simp only [gammaKernel, hpc, Complex.ofReal_cpow ht.le]

private theorem integral_gammaKernel {p : ℝ} (hp : 0 < p) {d : ℂ} (hd : 0 < d.re) :
    (∫ t in Ioi (0 : ℝ), gammaKernel p d t) = (Real.Gamma p : ℂ) * d ^ ((-p : ℝ) : ℂ) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
    (s := (p : ℂ)) (z := d) (by simpa using hp) hd
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_neg] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hpc : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
  simp only [gammaKernel, hpc, Complex.ofReal_cpow ht.le]

private theorem integral_norm_gammaKernel {p : ℝ} (hp : 0 < p) {d : ℂ} (hd : 0 < d.re) :
    (∫ t in Ioi (0 : ℝ), ‖gammaKernel p d t‖) = Real.Gamma p * d.re ^ (-p) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := p - 1) (b := d.re)
    zero_lt_one (by linarith) hd
  simp only [sub_add_cancel, div_one, Real.rpow_one, mul_one, neg_mul] at h
  rw [mul_comm (Real.Gamma p), ← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ‖((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-(d * (t : ℂ)))‖ =
    t ^ (p - 1) * Real.exp (-(d.re * t))
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Absolute integrability of the kernel in all three scalar variables at each strictly damped coefficient. -/
theorem integrable_angularInverseKernel {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {d u : ℂ} (hd : 0 < d.re) (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    Integrable (angularInverseKernel p d u) ((ν.prod ν).prod ν) := by
  have ha : 0 ≤ (angularPairing d (reflectAngle u)).re := angularPairing_nonneg_re hd.le
    (by simpa using hu') (by simpa using hu)
  have hD := integrable_gammaKernel hp hd
  have hConj := integrable_gammaKernel hp (d := conj d) (by simpa using hd)
  have hI := integrableOn_fractionalLaplaceIncrement hp hp₁ ha
  rw [show angularInverseKernel p d u = _ from funext (angularInverseKernel_factor p d u)]
  exact (hD.mul_prod hConj).mul_prod hI

/-- Pointwise compensated inverse-angle identity, with the exact three-variable Gamma factor. -/
theorem integral_angularInverseKernel {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {d u : ℂ} (hd : 0 < d.re) (hu : 0 < u.re + u.im) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    (∫ v, angularInverseKernel p d u v ∂(ν.prod ν).prod ν) =
      ((Real.Gamma p : ℂ) ^ 2 * ((Real.Gamma (1 - p) : ℂ) / (p : ℂ))) *
        angularPairing d⁻¹ u ^ (p : ℂ) := by
  dsimp only
  have ha : 0 < (angularPairing d (reflectAngle u)).re := by
    rw [angularPairing_re, reflectAngle_re, reflectAngle_im, add_comm u.im]
    exact mul_pos hd hu
  have hDC : 0 < (conj d).re := by simpa using hd
  have hInc := integral_fractional_laplace_increment hp hp₁ ha
  have hTwo : -(2 * p / 2) = -p := by ring
  have hPair := cpow_mul_conj_cpow_eq_abs_rpow hd (2 * p)
  rw [hTwo] at hPair
  rw [angularPairing_inv_cpow hd u p]
  simp_rw [angularInverseKernel_factor]
  rw [integral_prod_mul (fun v : ℝ × ℝ => gammaKernel p d v.1 * gammaKernel p (conj d) v.2),
    integral_prod_mul, integral_gammaKernel hp hd, integral_gammaKernel hp hDC]
  change _ * (∫ t in Ioi (0 : ℝ), incrementKernel p (angularPairing d (reflectAngle u)) t) = _
  simp only [incrementKernel, hInc]
  calc
    _ = ((Real.Gamma p : ℂ) ^ 2 * ((Real.Gamma (1 - p) : ℂ) / (p : ℂ))) *
        ((d ^ ((-p : ℝ) : ℂ) * (conj d) ^ ((-p : ℝ) : ℂ)) *
          angularPairing d (reflectAngle u) ^ (p : ℂ)) := by ring
    _ = _ := by rw [hPair, neg_mul]

private theorem integral_norm_angularInverseKernel_le {p K : ℝ} (hp : 0 < p)
    (hp₁ : p < 1) (hK : 0 ≤ K) {d u : ℂ} (hd : 0 < d.re) (hdu : ‖d‖ ≤ K * d.re)
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    (∫ v, ‖angularInverseKernel p d u v‖ ∂(ν.prod ν).prod ν) ≤
      (Real.Gamma p ^ 2 * (K * (u.re + u.im)) ^ p * fractionalIncrementConstant p) *
        d.re ^ (-p) := by
  dsimp only
  let a := angularPairing d (reflectAngle u)
  have ha : 0 ≤ a.re := angularPairing_nonneg_re hd.le (by simpa using hu') (by simpa using hu)
  have hA : ‖a‖ ≤ (K * (u.re + u.im)) * d.re := by
    calc
      _ ≤ ‖d‖ * (u.re + u.im) := by
        simpa [a, add_comm u.im] using angularPairing_norm_le (d := d) (u := reflectAngle u)
          (by simpa using hu') (by simpa using hu)
      _ ≤ (K * d.re) * (u.re + u.im) := mul_le_mul_of_nonneg_right hdu (add_nonneg hu hu')
      _ = _ := by ring
  have hIC : 0 ≤ fractionalIncrementConstant p := fractionalIncrementConstant_nonneg p
  have hInc := integral_norm_fractionalLaplaceIncrement_le hp hp₁ ha
  have hM := Real.rpow_le_rpow (norm_nonneg a) hA hp.le
  have hBoth : (∫ t in Ioi (0 : ℝ), ‖incrementKernel p a t‖) ≤
      ((K * (u.re + u.im)) * d.re) ^ p * fractionalIncrementConstant p :=
    hInc.trans (mul_le_mul_of_nonneg_right hM hIC)
  have hD : 0 < (conj d).re := by simpa using hd
  simp_rw [angularInverseKernel_factor, norm_mul]
  rw [integral_prod_mul (fun v : ℝ × ℝ => ‖gammaKernel p d v.1‖ * ‖gammaKernel p (conj d) v.2‖)
      (fun t : ℝ => ‖incrementKernel p a t‖),
    integral_prod_mul (fun t : ℝ => ‖gammaKernel p d t‖) (fun t : ℝ => ‖gammaKernel p (conj d) t‖),
    integral_norm_gammaKernel hp hd, integral_norm_gammaKernel hp hD, Complex.conj_re]
  calc
    _ ≤ (Real.Gamma p * d.re ^ (-p) * (Real.Gamma p * d.re ^ (-p))) *
        (((K * (u.re + u.im)) * d.re) ^ p * fractionalIncrementConstant p) :=
      mul_le_mul_of_nonneg_left hBoth (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hK (add_nonneg hu hu')) hd.le]
      have hCancel : d.re ^ (-p) * d.re ^ p = 1 := by
        rw [← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero]
      calc
        _ = (Real.Gamma p ^ 2 * (K * (u.re + u.im)) ^ p * fractionalIncrementConstant p) *
            d.re ^ (-p) * (d.re ^ (-p) * d.re ^ p) := by ring
        _ = _ := by rw [hCancel, mul_one]

/-- Fubini for the compensated angular kernel. The norm/re-part ratio is needed only
in the estimate of the integral, and the expectation requires just one inverse-real-part moment. -/
theorem integrable_prod_angularInverseKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {D : Ω → ℂ} (hD : Measurable D) {p K : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hK : 0 ≤ K) {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im)
    (hRe : ∀ᵐ x ∂μ, 0 < (D x).re) (hRatio : ∀ᵐ x ∂μ, ‖D x‖ ≤ K * (D x).re)
    (hInv : Integrable (fun x => (D x).re ^ (-p)) μ) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    Integrable (fun v : Ω × ((ℝ × ℝ) × ℝ) => angularInverseKernel p (D v.1) u v.2)
      (μ.prod ((ν.prod ν).prod ν)) := by
  dsimp only
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (v : Ω × ((ℝ × ℝ) × ℝ)) := angularInverseKernel p (D v.1) u v.2
  have hF : Measurable F := by unfold F angularInverseKernel angularPairing; fun_prop
  have hFM : AEStronglyMeasurable F (μ.prod ((ν.prod ν).prod ν)) := hF.aestronglyMeasurable
  apply (integrable_prod_iff hFM).2
  constructor
  · filter_upwards [hRe] with x hx
    exact integrable_angularInverseKernel hp hp₁ hx hu hu'
  · let c := Real.Gamma p ^ 2 * (K * (u.re + u.im)) ^ p * fractionalIncrementConstant p
    refine (hInv.const_mul c).mono' hFM.norm.integral_prod_right' ?_
    filter_upwards [hRe, hRatio] with x hx hxK
    dsimp only [F]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_norm_angularInverseKernel_le hp hp₁ hK hx hxK hu hu'

/-- The expected inverse angle depends only on the paired Laplace transform.
The two exponentials are kept in a single compensated kernel for Fubini. -/
theorem integral_inverseAngle_eq_compensatedLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {D : Ω → ℂ} (hD : Measurable D) {p K : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hK : 0 ≤ K) {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im)
    (hu₀ : 0 < u.re + u.im) (hRe : ∀ᵐ x ∂μ, 0 < (D x).re)
    (hRatio : ∀ᵐ x ∂μ, ‖D x‖ ≤ K * (D x).re)
    (hInv : Integrable (fun x => (D x).re ^ (-p)) μ) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    ((Real.Gamma p : ℂ) ^ 2 * ((Real.Gamma (1 - p) : ℂ) / (p : ℂ))) *
      (∫ x, angularPairing (D x)⁻¹ u ^ (p : ℂ) ∂μ) =
      ∫ v, (∫ x, angularInverseKernel p (D x) u v ∂μ) ∂(ν.prod ν).prod ν := by
  dsimp only
  rw [← integral_const_mul, ← integral_integral_swap
    (integrable_prod_angularInverseKernel hD hp hp₁ hK hu hu' hRe hRatio hInv)]
  apply integral_congr_ae
  filter_upwards [hRe] with x hx
  exact (integral_angularInverseKernel hp hp₁ (d := D x) hx hu₀).symm

end LevyProbe
