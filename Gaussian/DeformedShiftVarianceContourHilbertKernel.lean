module

public import Gaussian.ShiftMesoscopicVariance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The real Cauchy boundary kernel and its even differentiated kernel. -/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped NNReal

namespace LevyProbe

/-- The regularized Hilbert kernel with the orientation of LSY (6.130). -/
def deformedShiftVarianceContourHilbertKernel (ε d : ℝ) : ℝ := d/(d^2+ε^2)

/-- The derivative in the second real variable of the Hilbert kernel. -/
def deformedShiftVarianceContourHilbertEnergyKernel (ε d : ℝ) : ℝ :=
  (d^2-ε^2)/(d^2+ε^2)^2

theorem re_inv_deformedShiftVarianceContour_physicalPole (ε d : ℝ) :
    (((d:ℂ)+(ε:ℂ)*Complex.I)⁻¹).re = deformedShiftVarianceContourHilbertKernel ε d := by
  rw [Complex.inv_re,Complex.normSq_apply]
  simp [deformedShiftVarianceContourHilbertKernel,Complex.mul_im,Complex.mul_re,pow_two]

theorem continuous_deformedShiftVarianceContourHilbertKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (deformedShiftVarianceContourHilbertKernel ε) := by
  unfold deformedShiftVarianceContourHilbertKernel
  exact continuous_id.div ((continuous_id.pow 2).add continuous_const)
    (fun d => by positivity)

theorem continuous_deformedShiftVarianceContourHilbertEnergyKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (deformedShiftVarianceContourHilbertEnergyKernel ε) := by
  unfold deformedShiftVarianceContourHilbertEnergyKernel
  exact ((continuous_id.pow 2).sub continuous_const).div
    (((continuous_id.pow 2).add continuous_const).pow 2) (fun d => by positivity)

theorem deformedShiftVarianceContourHilbertEnergyKernel_neg (ε d : ℝ) :
    deformedShiftVarianceContourHilbertEnergyKernel ε (-d) =
      deformedShiftVarianceContourHilbertEnergyKernel ε d := by
  simp only [deformedShiftVarianceContourHilbertEnergyKernel,even_two.neg_pow]

theorem hasDerivAt_deformedShiftVarianceContourHilbertKernel_second
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    HasDerivAt (fun v => deformedShiftVarianceContourHilbertKernel ε (x-v))
      (deformedShiftVarianceContourHilbertEnergyKernel ε (x-y)) y := by
  let d (v : ℝ) := x-v
  have hD : HasDerivAt d (-1) y := by
    simpa [d] using (hasDerivAt_id y).const_sub x
  have hDen : d y^2+ε^2 ≠ 0 := by positivity
  have h := hD.fun_div ((hD.fun_pow 2).add_const (ε^2)) hDen
  convert h using 1 <;> simp only [deformedShiftVarianceContourHilbertKernel,
    deformedShiftVarianceContourHilbertEnergyKernel,d]; ring

/-- The exact pointwise comparison to the positive difference energy,
with an integrable Poisson-shaped error. -/
theorem abs_deformedShiftVarianceContourEnergy_sub_mesoscopic_le
    {f : ℝ → ℝ} {M : ℝ≥0} {S : Set ℝ} (hL : LipschitzOnWith M f S)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) {ε : ℝ} (hε : 0 < ε) :
    |(f x-f y)^2*deformedShiftVarianceContourHilbertEnergyKernel ε (x-y) -
      mesoscopicDifferenceQuotientSq f x y| ≤ 3*(M:ℝ)^2*(ε^2/((x-y)^2+ε^2)) := by
  by_cases hxy : x=y
  · subst y
    simp [mesoscopicDifferenceQuotientSq]
    positivity
  let d := x-y
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy
  have hDen : 0 < d^2+ε^2 := by positivity
  have hd2 : 0 < d^2 := sq_pos_of_ne_zero hd
  have hL' := hL.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at hL'
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hL' 2
  rw [sq_abs,mul_pow,sq_abs] at hSq
  have hEq : deformedShiftVarianceContourHilbertEnergyKernel ε d - (d^2)⁻¹ =
      -(ε^2*(3*d^2+ε^2)/(d^2*(d^2+ε^2)^2)) := by
    unfold deformedShiftVarianceContourHilbertEnergyKernel
    field_simp [hd,hDen.ne']
    ring
  change |(f x-f y)^2*deformedShiftVarianceContourHilbertEnergyKernel ε d -
      ((f x-f y)/d)^2| ≤ 3*(M:ℝ)^2*(ε^2/(d^2+ε^2))
  rw [div_pow,div_eq_mul_inv,← mul_sub,hEq,abs_mul,abs_of_nonneg (sq_nonneg _),abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ ε^2*(3*d^2+ε^2)/(d^2*(d^2+ε^2)^2))]
  calc
    _ ≤ ((M:ℝ)^2*d^2)*(ε^2*(3*d^2+ε^2)/(d^2*(d^2+ε^2)^2)) :=
      mul_le_mul_of_nonneg_right hSq (by positivity)
    _ = (M:ℝ)^2*ε^2*(3*d^2+ε^2)/(d^2+ε^2)^2 := by field_simp [hd,hDen.ne']
    _ ≤ (M:ℝ)^2*ε^2*(3*(d^2+ε^2))/(d^2+ε^2)^2 := by
      gcongr
      linarith [sq_nonneg ε]
    _ = _ := by field_simp [hDen.ne']

/-- The comparison error integrates to a constant times the lower height,
uniformly in the horizontal rectangle location. -/
theorem integral_Icc_deformedShiftVarianceContourPoisson_le
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Icc a b, ε^2/((x-y)^2+ε^2)) ≤ Real.pi*ε := by
  let F (y : ℝ) := -ε*Real.arctan ((x-y)/ε)
  have hF (y : ℝ) : HasDerivAt F (ε^2/((x-y)^2+ε^2)) y := by
    have hD : HasDerivAt (fun v => (x-v)/ε) (-1/ε) y := by
      simpa only [id_eq] using ((hasDerivAt_id y).const_sub x).div_const ε
    have h : HasDerivAt F (-ε*(1/(1+((x-y)/ε)^2)*(-1/ε))) y :=
      ((Real.hasDerivAt_arctan ((x-y)/ε)).comp y hD).const_mul (-ε)
    have hEq : 1+((x-y)/ε)^2 = ((x-y)^2+ε^2)/ε^2 := by
      field_simp [hε.ne']
      ring
    have hD₀ : 0 < (x-y)^2+ε^2 := by positivity
    convert h using 1
    rw [hEq]
    field_simp [hε.ne',hD₀.ne']
  have hC : Continuous (fun y => ε^2/((x-y)^2+ε^2)) :=
    continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
      (fun _ => by positivity)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun y _ => hF y) (hC.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hI
  rw [hI]
  have ha := Real.arctan_lt_pi_div_two ((x-a)/ε)
  have hb := Real.neg_pi_div_two_lt_arctan ((x-b)/ε)
  unfold F
  nlinarith only [mul_le_mul_of_nonneg_left ha.le hε.le,
    mul_le_mul_of_nonneg_left hb.le hε.le]

end LevyProbe
