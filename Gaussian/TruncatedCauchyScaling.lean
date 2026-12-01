module

public import Gaussian.TruncatedCauchyGenerator
public import Gaussian.TruncatedCauchyLaw
public import Gaussian.TruncatedCauchySymbol
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Reflection and dilation of the cutoff Cauchy kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The cutoff symbol is homogeneous under dilation of the frequency and
the jump range in opposite directions. -/
theorem truncatedCauchySymbol_mul_frequency (density cutoff frequency : ℝ) {a : ℝ} (ha : a ≠ 0) :
    truncatedCauchySymbol density cutoff (a*frequency) =
      a*truncatedCauchySymbol density (a*cutoff) frequency := by
  let g (z : ℝ) := (Real.sinc (frequency*z/2))^2
  have hChange : (∫ z in (0 : ℝ)..cutoff, (Real.sinc ((a*frequency)*z/2))^2) =
      a⁻¹*(∫ z in (0 : ℝ)..(a*cutoff), g z) := calc
    _ = ∫ z in (0 : ℝ)..cutoff, g (a*z) := by
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only [g]
      rw [show a*frequency*z/2 = frequency*(a*z)/2 by ring]
    _ = _ := by
      simpa only [mul_zero, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := cutoff) g ha
  unfold truncatedCauchySymbol
  rw [hChange]
  change density*(a*frequency)^2*(a⁻¹*(∫ z in (0 : ℝ)..(a*cutoff), g z)) =
    a*(density*frequency^2*(∫ z in (0 : ℝ)..(a*cutoff), g z))
  field_simp [ha]

/-- The cutoff Cauchy law is invariant under reflection about the origin. -/
theorem map_neg_truncatedCauchyLaw (time density cutoff : ℝ≥0) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ).map (fun x : ℝ => -x) =
      truncatedCauchyLaw time density cutoff := by
  apply Measure.ext_of_charFun
  funext frequency
  rw [show (fun x : ℝ => -x) = (fun x => (-1 : ℝ)*x) from funext (fun x => (neg_one_mul x).symm),
    charFun_map_mul, neg_one_mul, charFun_truncatedCauchyLaw, charFun_truncatedCauchyLaw,
    truncatedCauchySymbol_neg]

/-- Dilation of positions by `a` scales both the time and the cutoff by `a`. -/
theorem map_mul_truncatedCauchyLaw {a : ℝ≥0} (ha : 0 < a) (time density cutoff : ℝ≥0) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ).map ((a : ℝ) * ·) =
      truncatedCauchyLaw (a*time) density (a*cutoff) := by
  have ha' : 0 < (a : ℝ) := ha
  apply Measure.ext_of_charFun
  funext frequency
  rw [charFun_map_mul, charFun_truncatedCauchyLaw, charFun_truncatedCauchyLaw,
    truncatedCauchySymbol_mul_frequency _ _ _ ha'.ne', NNReal.coe_mul, NNReal.coe_mul]
  congr 1
  push_cast
  ring

/-- `universalityperturbation2`: the positive-time cutoff density is even. -/
theorem even_truncatedCauchyLebesgueDensity {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    Function.Even (truncatedCauchyLebesgueDensity time density cutoff) := by
  intro x
  rw [truncatedCauchyLebesgueDensity_eq_integral_cos hTime hDensity hCutoff (-x),
    truncatedCauchyLebesgueDensity_eq_integral_cos hTime hDensity hCutoff x]
  simp only [mul_neg, Real.cos_neg]

/-- The spatial derivatives of the cutoff density alternate in parity. -/
theorem iteratedDeriv_truncatedCauchyLebesgueDensity_neg {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) (-x) =
      (-1 : ℝ)^k*iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have h := iteratedDeriv_comp_neg k p (-x)
  rw [show (fun y => p (-y)) = p from funext (even_truncatedCauchyLebesgueDensity hTime hDensity hCutoff),
    neg_neg, smul_eq_mul] at h
  exact h

/-- `universalityperturbation2`: exact scaling of the cutoff density in
positive time, as used in LSY v4 §5 before (5.4). -/
theorem truncatedCauchyLebesgueDensity_mul_space_time_cutoff {a time density cutoff : ℝ≥0}
    (ha : 0 < a) (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchyLebesgueDensity (a*time) density (a*cutoff) ((a : ℝ)*x) =
      (a : ℝ)⁻¹ * truncatedCauchyLebesgueDensity time density cutoff x := by
  let g (ξ : ℝ) := Real.cos (2*Real.pi*ξ*x)*Real.exp (-(time : ℝ)*
    truncatedCauchySymbol density cutoff (2*Real.pi*ξ))
  have ha' : 0 < (a : ℝ) := ha
  rw [truncatedCauchyLebesgueDensity_eq_integral_cos (mul_pos ha hTime) hDensity (mul_pos ha hCutoff),
    truncatedCauchyLebesgueDensity_eq_integral_cos hTime hDensity hCutoff x]
  calc
    _ = ∫ ξ : ℝ, g ((a : ℝ)*ξ) := by
      congr 1
      funext ξ
      dsimp only [g]
      rw [NNReal.coe_mul, NNReal.coe_mul, show 2*Real.pi*((a : ℝ)*ξ) = (a : ℝ)*(2*Real.pi*ξ) by ring,
        truncatedCauchySymbol_mul_frequency _ _ _ ha'.ne']
      congr 1 <;> congr 1 <;> ring
    _ = _ := by
      simpa only [abs_of_pos (inv_pos.mpr ha'), smul_eq_mul] using Measure.integral_comp_mul_left g (a : ℝ)

/-- Scaling space and time by the cutoff reduces the density to unit cutoff. -/
theorem truncatedCauchyLebesgueDensity_eq_unit_cutoff {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchyLebesgueDensity time density cutoff x = (cutoff : ℝ)⁻¹ *
      truncatedCauchyLebesgueDensity (time/cutoff) density 1 (x/(cutoff : ℝ)) := by
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  have h := truncatedCauchyLebesgueDensity_mul_space_time_cutoff hCutoff (div_pos hTime hCutoff)
    hDensity (by norm_num : (0 : ℝ≥0) < 1) (x/(cutoff : ℝ))
  rw [mul_div_cancel₀ time hCutoff.ne', mul_one, mul_div_cancel₀ x hCutoff'.ne'] at h
  exact h

end LevyProbe
