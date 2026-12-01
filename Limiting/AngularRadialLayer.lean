module

public import Limiting.DampedMomentIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The radial part of the normalized angular fixed-point map. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The BG radial layer, with the fractional rate first and the linear rate second. -/
def angularRadialLayer (β : ℝ) (A B : ℂ) : ℂ :=
  (β : ℂ) * dampedMomentIntegral β β B A

/-- Substitution of the fractional radial coordinate gives the exact reciprocal at zero height. -/
theorem angularRadialLayer_zero {β : ℝ} (hβ : 0 < β) {A : ℂ} (hA : 0 < A.re) :
    angularRadialLayer β A 0 = A⁻¹ := by
  let F (y : ℝ) := Complex.exp (-A * (y : ℂ))
  rw [angularRadialLayer, dampedMomentIntegral, ← integral_const_mul]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (β * t ^ (β - 1)) • F (t ^ β) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change (β : ℂ) * (((t ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * 0 - ((t ^ β : ℝ) : ℂ) * A)) = (β * t ^ (β - 1)) • F (t ^ β)
      rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc]
      simp only [mul_zero, zero_sub, F, neg_mul, mul_comm ((t ^ β : ℝ) : ℂ) A]
    _ = ∫ y in Ioi (0 : ℝ), F y := integral_comp_rpow_Ioi_of_pos hβ
    _ = A⁻¹ := by
      have h := integral_exp_mul_complex_Ioi (a := -A) (by simpa using hA) 0
      simpa [F] using h

/-- Differentiating the fractional coefficient increases the moment order by β. -/
theorem hasDerivAt_dampedMomentIntegral_fractional {β q : ℝ} (hβ : 0 < β) (hq : 0 < q)
    {A B : ℂ} (hA : 0 < A.re) (hB : 0 ≤ B.re) :
    HasDerivAt (dampedMomentIntegral β q B) (-dampedMomentIntegral β (q + β) B A) A := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let a := A.re / 2
  let S := {x : ℂ | a < x.re}
  let F (x : ℂ) := dampedMomentKernel β q B x
  let D (x : ℂ) (t : ℝ) := -dampedMomentKernel β (q + β) B x t
  let bound (t : ℝ) := t ^ (q + β - 1) * Real.exp (-(a * t ^ β))
  have ha : 0 < a := half_pos hA
  have hS : S ∈ 𝓝 A := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [a]; linarith)
  have hM (q' : ℝ) (x : ℂ) : Measurable (dampedMomentKernel β q' B x) := by
    have hP : Measurable (fun t : ℝ => ((B, x), t)) := measurable_const.prodMk measurable_id
    exact (measurable_dampedMomentKernel β q').comp hP
  have hInt : Integrable bound μ := by
    simpa only [bound, μ, IntegrableOn, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := q + β - 1) (by linarith) hβ ha)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := S) (F := F) (F' := D)
    (bound := bound) hS (Eventually.of_forall fun x => (hM q x).aestronglyMeasurable)
    (integrableOn_dampedMomentKernel hβ hq hB hA.le (Or.inr hA))
    (hM (q + β) A).neg.aestronglyMeasurable ?_ hInt ?_
  · have hDeriv := h.2
    change HasDerivAt (dampedMomentIntegral β q B) (∫ t, -dampedMomentKernel β (q + β) B A t ∂μ) A at hDeriv
    rw [integral_neg] at hDeriv
    exact hDeriv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hxt : a < x.re := hx
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    change ‖-dampedMomentKernel β (q + β) B x t‖ ≤ _
    rw [norm_neg, norm_dampedMomentKernel ht₀]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht₀ _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht₀ hB, mul_le_mul_of_nonneg_left hxt.le (Real.rpow_nonneg ht₀ β)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    have ht₀ : 0 < t := mem_Ioi.mp ht
    let e := -((t ^ β : ℝ) : ℂ)
    let c := -(t : ℂ) * B
    let w : ℂ := (t ^ (q - 1) : ℝ)
    have h := (((hasDerivAt_id x).const_mul e).const_add c).cexp.const_mul w
    have hF : (fun x => F x t) = (fun x => w * Complex.exp (c + e * id x)) := by
      funext x
      unfold F dampedMomentKernel c e w
      simp only [id_eq, neg_mul, sub_eq_add_neg]
    rw [hF]
    convert h using 1
    change -(↑(t ^ (q + β - 1)) * Complex.exp (c - (↑(t ^ β) : ℂ) * x)) =
      w * (Complex.exp (c + e * id x) * (e * 1))
    rw [id_eq, mul_one, show q + β - 1 = (q - 1) + β by ring, Real.rpow_add ht₀, Complex.ofReal_mul]
    unfold e w
    simp only [neg_mul, sub_eq_add_neg]
    ring

theorem hasDerivAt_angularRadialLayer_fractional {β : ℝ} (hβ : 0 < β) {A B : ℂ}
    (hA : 0 < A.re) (hB : 0 ≤ B.re) :
    HasDerivAt (fun X => angularRadialLayer β X B)
      (-(β : ℂ) * dampedMomentIntegral β (2 * β) B A) A := by
  have h := (hasDerivAt_dampedMomentIntegral_fractional hβ hβ hA hB).const_mul (β : ℂ)
  simpa only [angularRadialLayer, mul_neg, neg_mul, two_mul] using h

end LevyProbe
