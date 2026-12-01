module

public import Limiting.PositiveStable
public import Limiting.SectorGeometry
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-! The scalar resolvent moments as integrals against the positive stable law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- `psi`: the denominator driven by the positive stable variable. -/
def stableDenominator (p : ℝ) (z w : ℂ) (l : ℝ) : ℂ :=
  -Complex.I * z + (l : ℂ) * w ^ ((p⁻¹ : ℝ) : ℂ)

theorem im_le_stableDenominator_re {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {z w : ℂ} (hw : sector p w) {l : ℝ} (hl : 0 ≤ l) :
    z.im ≤ (stableDenominator p z w l).re := by
  unfold stableDenominator
  simp only [Complex.add_re, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg,
    Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg hl (re_cpow_inv_nonneg hp hp₁ hw))

/-- `psi`: Fubini and the Gamma integral give the full scalar inverse-moment identity. -/
theorem laplaceMoment_eq_integral_stableDenominator {p κ : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hκ : 0 < κ) {z w : ℂ} (hz : 0 < z.im) (hw : sector p w) :
    Integrable (fun l => stableDenominator p z w l ^ ((-κ : ℝ) : ℂ)) (positiveStableMeasure p) ∧
      laplaceMoment p (κ - 1) z w = (Real.Gamma κ : ℂ) *
        ∫ l, stableDenominator p z w l ^ ((-κ : ℝ) : ℂ) ∂positiveStableMeasure p := by
  let μ := positiveStableMeasure p
  let ν := volume.restrict (Ioi (0 : ℝ))
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let a := -Complex.I * z
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  let D (l : ℝ) := stableDenominator p z w l
  let G (l t : ℝ) := ((t ^ (κ - 1) : ℝ) : ℂ) * Complex.exp (-(D l * (t : ℂ)))
  let major (t : ℝ) := t ^ (κ - 1) * Real.exp (-(z.im * t))
  have hu : 0 ≤ u.re := re_cpow_inv_nonneg hp hp₁.le hw
  have hmajor : Integrable major ν := by
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := κ - 1)
      (by linarith) zero_lt_one hz
    simpa only [major, ν, IntegrableOn, Real.rpow_one, neg_mul] using hint
  have hmeas : Measurable (uncurry G) := by
    unfold uncurry G D stableDenominator
    fun_prop
  have hG : Integrable (uncurry G) (μ.prod ν) := by
    refine (hmajor.comp_snd μ).mono' hmeas.aestronglyMeasurable ?_
    have hset : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 < x.2} := by
      exact (measurableSet_Ici.preimage measurable_fst).inter
        (measurableSet_Ioi.preimage measurable_snd)
    have haep : ∀ᵐ x ∂μ.prod ν, 0 ≤ x.1 ∧ 0 < x.2 :=
      (Measure.ae_prod_iff_ae_ae hset).mpr ((ae_nonneg_positiveStableMeasure hp hp₁).mono
        (fun l hl => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ⟨hl, ht⟩))
    filter_upwards [haep] with x hx
    have ht : 0 ≤ x.2 := hx.2.le
    have hpow := Real.rpow_nonneg ht (κ - 1)
    change ‖((x.2 ^ (κ - 1) : ℝ) : ℂ) * Complex.exp (-(D x.1 * (x.2 : ℂ)))‖ ≤ major x.2
    rw [norm_mul, Complex.norm_of_nonneg hpow, Complex.norm_exp,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    unfold major
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (im_le_stableDenominator_re hp hp₁.le hw hx.1) ht))) hpow
  have hreal (l : ℝ) (hl : 0 ≤ l) : 0 < (D l).re :=
    hz.trans_le (im_le_stableDenominator_re hp hp₁.le hw hl)
  have hGamma (l : ℝ) (hl : 0 ≤ l) :
      (∫ t, G l t ∂ν) = (Real.Gamma κ : ℂ) * D l ^ ((-κ : ℝ) : ℂ) := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (s := (κ : ℂ)) (z := D l) (by simpa using hκ) (hreal l hl)
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_neg] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hκcast : (κ : ℂ) - 1 = ((κ - 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [G, hκcast, Complex.ofReal_cpow ht.le]
  have hGint (t : ℝ) (ht : 0 < t) :
      (∫ l, G l t ∂μ) = ((t ^ (κ - 1) : ℝ) : ℂ) * laplaceIntegrand p z w t := by
    have hsplit (l : ℝ) : G l t =
        (((t ^ (κ - 1) : ℝ) : ℂ) * Complex.exp (-(a * (t : ℂ)))) *
          Complex.exp (-(((t : ℂ) * u) * (l : ℂ))) := by
      unfold G D stableDenominator a u
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    have harg : Complex.arg (t : ℂ) + u.arg ∈ Ioc (-Real.pi) Real.pi := by
      simpa [Complex.arg_ofReal_of_nonneg ht.le] using u.arg_mem_Ioc
    have hpow : (((t : ℝ) : ℂ) * u) ^ (p : ℂ) = ((t ^ p : ℝ) : ℂ) * w := by
      rw [Complex.mul_cpow harg, ← Complex.ofReal_cpow ht.le]
      exact congrArg (fun x : ℂ => ((t ^ p : ℝ) : ℂ) * x) (cpow_inv_cpow_eq hp hp₁.le hw)
    simp_rw [hsplit, integral_const_mul]
    rw [integral_cexp_neg_mul_positiveStableMeasure hp hp₁
      (by simpa [Complex.re_ofReal_mul] using mul_nonneg ht.le hu), hpow]
    have hexp : -(a * (t : ℂ)) = Complex.I * (t : ℂ) * z := by
      dsimp [a]
      ring
    rw [hexp, mul_assoc]
    unfold laplaceIntegrand
    apply congrArg (fun v : ℂ => ((t ^ (κ - 1) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (t : ℂ) * z) * v))
    apply congrArg Complex.exp
    change -(Real.Gamma (1 - p) : ℂ) * (((t ^ p : ℝ) : ℂ) * w) =
      -(Real.Gamma (1 - p) * t ^ p : ℝ) * w
    push_cast
    ring
  constructor
  · have hintegral := hG.integral_prod_left.const_mul ((Real.Gamma κ : ℂ)⁻¹)
    refine hintegral.congr ?_
    filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
    change (Real.Gamma κ : ℂ)⁻¹ * (∫ t, G l t ∂ν) = D l ^ ((-κ : ℝ) : ℂ)
    rw [hGamma l hl, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hκ).ne'
  · calc
      laplaceMoment p (κ - 1) z w = ∫ t, ∫ l, G l t ∂μ ∂ν := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact (hGint t ht).symm
      _ = ∫ l, ∫ t, G l t ∂ν ∂μ := (integral_integral_swap hG).symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl using hGamma l hl

/-- `psi`: fractional inverse-moment Laplace representation of the sector map. -/
theorem phi_eq_integral_stableDenominator {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 < z.im) (hw : sector (α / 2) w) :
    phi α z w =
      ∫ l, stableDenominator (α / 2) z w l ^ ((-(α / 2) : ℝ) : ℂ)
        ∂positiveStableMeasure (α / 2) := by
  have hp : 0 < α / 2 := by linarith
  have h := (laplaceMoment_eq_integral_stableDenominator hp (by linarith) hp hz hw).2
  rw [phi_eq_laplaceMoment, h, mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'

/-- `psi`: the first inverse-moment Laplace representation. -/
theorem psi_eq_integral_stableDenominator {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 < z.im) (hw : sector (α / 2) w) :
    psi α z w = ∫ l, (stableDenominator (α / 2) z w l)⁻¹ ∂positiveStableMeasure (α / 2) := by
  have h := (laplaceMoment_eq_integral_stableDenominator (κ := 1)
    (by linarith) (by linarith) zero_lt_one hz hw).2
  simpa [psi_eq_laplaceMoment, Real.Gamma_one, Complex.cpow_neg_one] using h

end LevyProbe
