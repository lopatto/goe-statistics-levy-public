module

public import Gaussian.TruncatedCauchyDensity
import Gaussian.TruncatedCauchyFourierMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Time differentiation and the symmetric integral generator of the cutoff Cauchy flow. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: pair opposite jumps in the symmetric
principal-value generator in LSY v4, equation (3.88). -/
def truncatedCauchySymmetricGenerator (density cutoff : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  density * ∫ z in Ioc 0 cutoff, (f (x+z) + f (x-z) - 2*f x) / z^2

private def cauchyCosineIntegrand (time density cutoff x ξ : ℝ) : ℝ :=
  Real.cos (2*Real.pi*ξ*x) *
    Real.exp (-time * truncatedCauchySymbol density cutoff (2*Real.pi*ξ))

private theorem integrable_cauchyCosineIntegrand {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    Integrable (cauchyCosineIntegrand time density cutoff x) := by
  have hScale : 2 * Real.pi ≠ 0 := by positivity
  have hE := (integrable_abs_pow_mul_truncatedCauchyExp hTime hDensity hCutoff 0).comp_mul_left' hScale
  simp only [pow_zero, one_mul] at hE
  have hSymbol := continuous_truncatedCauchySymbol density hCutoff.le
  refine hE.mono' (by unfold cauchyCosineIntegrand; fun_prop) ?_
  filter_upwards with ξ
  rw [cauchyCosineIntegrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _)

/-- `universalityperturbation2`: the cutoff density is the real cosine
inverse transform of its even characteristic function. -/
theorem truncatedCauchyLebesgueDensity_eq_integral_cos {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchyLebesgueDensity time density cutoff x =
      ∫ ξ : ℝ, Real.cos (2*Real.pi*ξ*x) *
        Real.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff (2*Real.pi*ξ)) := by
  unfold truncatedCauchyLebesgueDensity probabilityCharFunDensity
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hScale : 2 * Real.pi ≠ 0 := by positivity
  have hIntegrable := (integrable_charFun_truncatedCauchyLaw hTime hDensity hCutoff).comp_mul_left' hScale
  let f (ξ : ℝ) :=
    Complex.exp (↑(-2*Real.pi*ξ*x) * Complex.I) •
      charFun (truncatedCauchyLaw time density cutoff) (2*Real.pi*ξ)
  have hInt : Integrable f := by
    refine hIntegrable.mono (by dsimp [f]; fun_prop) ?_
    filter_upwards with ξ
    rw [show f ξ = Complex.exp (↑(-2*Real.pi*ξ*x) * Complex.I) •
      charFun (truncatedCauchyLaw time density cutoff) (2*Real.pi*ξ) by rfl,
      norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  change RCLike.re (∫ ξ, f ξ) = _
  rw [← integral_re hInt]
  apply integral_congr_ae
  filter_upwards with ξ
  have hChar : charFun (truncatedCauchyLaw time density cutoff) (2*Real.pi*ξ) =
      (Real.exp (-(time : ℝ) * truncatedCauchySymbol density cutoff (2*Real.pi*ξ)) : ℂ) := by
    rw [charFun_truncatedCauchyLaw, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  dsimp [f]
  rw [hChar, Complex.mul_re, Complex.ofReal_re,
     Complex.ofReal_im, mul_zero, sub_zero]
  rw [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  simp [Real.cos_neg]

private theorem hasDerivAt_integral_cauchyCosineIntegrand {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ ξ, cauchyCosineIntegrand s density cutoff x ξ)
      (∫ ξ : ℝ, -truncatedCauchySymbol density cutoff (2*Real.pi*ξ) *
        cauchyCosineIntegrand time density cutoff x ξ) time := by
  let ψ (ξ : ℝ) := truncatedCauchySymbol density cutoff (2*Real.pi*ξ)
  let F (s : ℝ) := cauchyCosineIntegrand s density cutoff x
  let F' (s ξ : ℝ) := -ψ ξ * F s ξ
  let B (ξ : ℝ) :=
    density * cutoff * (|2*Real.pi*ξ|^2 * Real.exp (-(time/2)*ψ ξ))
  have hScale : 2 * Real.pi ≠ 0 := by positivity
  have hψ : Continuous ψ :=
    (continuous_truncatedCauchySymbol density hCutoff.le).comp (by fun_prop)
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) volume := by
    unfold F cauchyCosineIntegrand
    change AEStronglyMeasurable (fun ξ : ℝ => Real.cos (2*Real.pi*ξ*x) *
      Real.exp (-s*ψ ξ)) volume
    fun_prop
  have hMeas' : AEStronglyMeasurable (F' time) volume :=
    hψ.neg.aestronglyMeasurable.mul (hMeas time)
  have hInt : Integrable (F time) := integrable_cauchyCosineIntegrand hTime hDensity hCutoff x
  have hB : Integrable B := by
    have h := integrable_abs_pow_mul_truncatedCauchyExp (half_pos hTime) hDensity hCutoff 2
    exact (h.comp_mul_left' hScale).const_mul _
  have hDeriv (s ξ : ℝ) : HasDerivAt (fun u => F u ξ) (F' s ξ) s := by
    have hInner := ((hasDerivAt_id s).neg.mul_const (ψ ξ))
    have hExp := (Real.hasDerivAt_exp (-s*ψ ξ)).comp s hInner
    convert hExp.const_mul (Real.cos (2*Real.pi*ξ*x)) using 1
    · rfl
    · simp only [F', F, cauchyCosineIntegrand, neg_one_mul, ψ]
      ring
  have hNorm (ξ s : ℝ) (hs : time/2 < s) : ‖F' s ξ‖ ≤ B ξ := by
    have hψNonneg : 0 ≤ ψ ξ := truncatedCauchySymbol_nonneg hDensity.le hCutoff.le _
    have hψle : ψ ξ ≤ density * (2*Real.pi*ξ)^2 * cutoff :=
      truncatedCauchySymbol_le hDensity.le hCutoff.le _
    have hExp : Real.exp (-s*ψ ξ) ≤ Real.exp (-(time/2)*ψ ξ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) hψNonneg)
    change |(-ψ ξ) * (Real.cos (2*Real.pi*ξ*x) * Real.exp (-s*ψ ξ))| ≤ B ξ
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hψNonneg, Real.abs_exp]
    calc
      _ ≤ ψ ξ * Real.exp (-s*ψ ξ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _))
          hψNonneg
      _ ≤ _ := by
        have H := mul_le_mul hψle hExp (Real.exp_nonneg _) (by positivity : 0 ≤ density * (2*Real.pi*ξ)^2 * cutoff)
        dsimp only [B]
        rw [sq_abs]
        convert H using 1
        ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (F := F) (F' := F') (s := Ioi (time/2)) (bound := B)
    (Ioi_mem_nhds (half_lt_self hTime)) (Eventually.of_forall hMeas) hInt hMeas'
    (ae_of_all _ fun ξ s hs => hNorm ξ s hs) hB (ae_of_all _ fun ξ s _ => hDeriv s ξ)).2

private theorem cos_deficit_div_sq_le (a z : ℝ) :
    (1 - Real.cos (a*z)) / z^2 ≤ a^2/2 := by
  by_cases hz : z = 0
  · simp [hz]
    positivity
  apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).mpr
  have h := Real.one_sub_sq_div_two_le_cos (x := a*z)
  rw [mul_pow] at h
  linarith

private theorem truncatedCauchySymmetricGenerator_cosineIntegral {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchySymmetricGenerator density cutoff
        (fun y => ∫ ξ, cauchyCosineIntegrand time density cutoff y ξ) x =
      ∫ ξ : ℝ, -truncatedCauchySymbol density cutoff (2*Real.pi*ξ) *
        cauchyCosineIntegrand time density cutoff x ξ := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 cutoff)
  let G (ξ z : ℝ) := -2 * cauchyCosineIntegrand time density cutoff x ξ *
    ((1 - Real.cos ((2*Real.pi*ξ)*z)) / z^2)
  let B (ξ : ℝ) := |2*Real.pi*ξ|^2 *
    Real.exp (-time * truncatedCauchySymbol density cutoff (2*Real.pi*ξ))
  have hSymbolCont := continuous_truncatedCauchySymbol density hCutoff.le
  have hScale : 2 * Real.pi ≠ 0 := by positivity
  have hB : Integrable B :=
    (integrable_abs_pow_mul_truncatedCauchyExp hTime hDensity hCutoff 2).comp_mul_left' hScale
  have hG : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod μ) := by
    have hMeas : Measurable (Function.uncurry G) := by
      dsimp [Function.uncurry, G, cauchyCosineIntegrand]
      fun_prop
    let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    refine (hB.mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards with q
    change |(-2 : ℝ) * cauchyCosineIntegrand time density cutoff x q.1 *
        ((1 - Real.cos ((2*Real.pi*q.1)*q.2)) / q.2^2)| ≤ B q.1 * 1
    have hNonneg : 0 ≤ (1 - Real.cos ((2*Real.pi*q.1)*q.2)) / q.2^2 :=
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg hNonneg, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      cauchyCosineIntegrand, abs_mul, Real.abs_exp, mul_one]
    have hAbs : |Real.cos (2*Real.pi*q.1*x)| ≤ 1 := Real.abs_cos_le_one _
    have h1 := mul_le_of_le_one_left (Real.exp_nonneg (-time *
      truncatedCauchySymbol density cutoff (2*Real.pi*q.1))) hAbs
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    refine (mul_le_mul_of_nonneg_right h2 hNonneg).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (cos_deficit_div_sq_le (2*Real.pi*q.1) q.2)
      (show 0 ≤ 2*Real.exp (-time * truncatedCauchySymbol density cutoff (2*Real.pi*q.1)) by positivity)
    dsimp only [B]
    rw [sq_abs]
    convert h3 using 1
    ring
  have hDifference (z : ℝ) :
      (∫ ξ, G ξ z) =
        ((∫ ξ, cauchyCosineIntegrand time density cutoff (x+z) ξ) +
          (∫ ξ, cauchyCosineIntegrand time density cutoff (x-z) ξ) -
            2*(∫ ξ, cauchyCosineIntegrand time density cutoff x ξ)) / z^2 := by
    have hPlus := integrable_cauchyCosineIntegrand hTime hDensity hCutoff (x+z)
    have hMinus := integrable_cauchyCosineIntegrand hTime hDensity hCutoff (x-z)
    have h0 := integrable_cauchyCosineIntegrand hTime hDensity hCutoff x
    have hSum : Integrable (fun ξ => cauchyCosineIntegrand time density cutoff (x+z) ξ +
        cauchyCosineIntegrand time density cutoff (x-z) ξ) := hPlus.add hMinus
    have hDouble : Integrable (fun ξ => 2*cauchyCosineIntegrand time density cutoff x ξ) :=
      h0.const_mul 2
    rw [← integral_const_mul, ← integral_add hPlus hMinus,
      ← integral_sub hSum hDouble, div_eq_mul_inv, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [G, cauchyCosineIntegrand]
    rw [show 2*Real.pi*ξ*(x+z) = 2*Real.pi*ξ*x + (2*Real.pi*ξ)*z by ring,
      show 2*Real.pi*ξ*(x-z) = 2*Real.pi*ξ*x - (2*Real.pi*ξ)*z by ring,
      Real.cos_add, Real.cos_sub]
    ring
  unfold truncatedCauchySymmetricGenerator
  calc
    _ = density * ∫ z, (∫ ξ, G ξ z) ∂μ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      exact (hDifference z).symm
    _ = density * ∫ ξ, (∫ z, G ξ z ∂μ) := by rw [integral_integral_swap hG]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [truncatedCauchySymbol_integral hCutoff.le, intervalIntegral.integral_of_le hCutoff.le]
      dsimp [G, μ]
      rw [integral_const_mul]
      ring

/-- `universalityperturbation2`: the cutoff density solves the symmetric
continuum equation in LSY v4 (3.88) at every positive time. -/
theorem hasDerivAt_truncatedCauchyLebesgueDensity {time : ℝ} {density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    HasDerivAt (fun s : ℝ => truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff x)
      (truncatedCauchySymmetricGenerator density cutoff
        (truncatedCauchyLebesgueDensity (Real.toNNReal time) density cutoff) x) time := by
  have hD : 0 < (density : ℝ) := hDensity
  have hC : 0 < (cutoff : ℝ) := hCutoff
  have hEq (s : ℝ) (hs : 0 < s) (y : ℝ) :
      truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff y =
        ∫ ξ, cauchyCosineIntegrand s density cutoff y ξ := by
    have hS : 0 < Real.toNNReal s := by
      apply NNReal.coe_pos.mp
      rwa [Real.coe_toNNReal _ hs.le]
    simpa only [Real.coe_toNNReal _ hs.le, cauchyCosineIntegrand] using
      truncatedCauchyLebesgueDensity_eq_integral_cos hS hDensity hCutoff y
  have hEventually : (fun s : ℝ =>
      truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff x) =ᶠ[𝓝 time]
        (fun s : ℝ => ∫ ξ, cauchyCosineIntegrand s density cutoff x ξ) := by
    filter_upwards [Ioi_mem_nhds hTime] with s hs using hEq s hs x
  have h := (hasDerivAt_integral_cauchyCosineIntegrand hTime hD hC x).congr_of_eventuallyEq hEventually
  rw [← truncatedCauchySymmetricGenerator_cosineIntegral hTime hD hC x,
    ← funext (hEq time hTime)] at h
  exact h

end LevyProbe
