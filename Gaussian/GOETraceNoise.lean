module

public import Gaussian.DysonOUForward
public import Gaussian.GOEDysonCoefficients
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! One-increment Gaussian laws and the exact matrix linear-observation second moment. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity
open scoped ENNReal NNReal RealInnerProductSpace

namespace LevyProbe

private theorem map_gaussE_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : E) {v : ℝ} (hv : 0 ≤ v) :
    (gaussE E v).map (fun A : E => inner ℝ T A) = gaussianReal 0 (v * ‖T‖^2).toNNReal := by
  let f (A : E) := Real.sqrt v • A
  let L : StrongDual ℝ E := innerSL ℝ (Real.sqrt v • T)
  have hF : Measurable f := by unfold f; fun_prop
  have hM : Measurable (fun A : E => inner ℝ T A) := (innerSL ℝ T).continuous.measurable
  have h : (fun A : E => inner ℝ T A) ∘ f = L := by
    funext A
    change inner ℝ T (Real.sqrt v • A) = inner ℝ (Real.sqrt v • T) A
    rw [real_inner_smul_right, real_inner_smul_left]
  have hN : ‖L‖^2 = v * ‖T‖^2 := by
    unfold L
    rw [innerSL_apply_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hv]
  rw [gaussE, Measure.map_map hM hF, h, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, hN]

/-- A fixed real symmetric matrix test pairs with a fresh GOE increment as a centered Gaussian
of variance `(2s/n) ‖T‖²` in the Hilbert–Schmidt norm. -/
theorem map_scaled_goe_inner {n : ℕ} (T : Herm ℝ n) {s : ℝ} (hs : 0 ≤ s) :
    ((goe n).map (fun w : UpperEntries n => Real.sqrt s • w)).map
      (fun w => inner ℝ T (Herm.ofPair w)) =
        gaussianReal 0 (2*s / (n : ℝ) * ‖T‖^2).toNNReal := by
  let c := Real.sqrt s
  let f (w : UpperEntries n) := c • w
  let L (A : Herm ℝ n) := inner ℝ T A
  let F (A : Herm ℝ n) := inner ℝ (c • T) A
  have hf : Measurable f := by unfold f; fun_prop
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  have hL : Measurable L := (innerSL ℝ T).continuous.measurable
  have hF : Measurable F := (innerSL ℝ (c • T)).continuous.measurable
  have hEq : (L ∘ Herm.ofPair) ∘ f = F ∘ Herm.ofPair := by
    funext w
    change inner ℝ T (Herm.ofPair (c • w)) = inner ℝ (c • T) (Herm.ofPair w)
    rw [real_inner_smul_left, Herm.inner_eq_trace, Herm.inner_eq_trace,
      toMatrix_ofPair_real_eq_symmetricFill, toMatrix_ofPair_real_eq_symmetricFill]
    change (T.toMatrix * (c • symmetricFill w)).trace = c * (T.toMatrix * symmetricFill w).trace
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hv : 0 ≤ gaussVar ℝ n := by simp [gaussVar, betaF]; positivity
  change ((goe n).map f).map (L ∘ Herm.ofPair) = _
  rw [Measure.map_map (hL.comp hp) hf, hEq, ← Measure.map_map hF hp,
    goe_map_ofPair_eq_gaussH, gaussH, map_gaussE_inner (c • T) hv]
  congr 1
  apply congrArg Real.toNNReal
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  simp only [gaussVar, betaF, CommSemiring.finrank_self]
  norm_num
  ring

/-- A measurable test from the state pairs with an independent scaled GOE with mean zero. -/
theorem integral_scaled_goe_inner_prod_eq_zero {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {T : X → Herm ℝ n} {s : ℝ} (hs : 0 ≤ s) :
    let ν := (goe n).map (fun w : UpperEntries n => Real.sqrt s • w)
    (∫ p, inner ℝ (T p.1) (Herm.ofPair p.2) ∂(μ.prod ν)) = 0 := by
  intro ν
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  let F (p : X × UpperEntries n) := inner ℝ (T p.1) (Herm.ofPair p.2)
  change (∫ p, F p ∂(μ.prod ν)) = 0
  by_cases hF : Integrable F (μ.prod ν)
  · rw [integral_prod F hF]
    have hInner (x : X) : (∫ w, F (x, w) ∂ν) = 0 := by
      have hL : Measurable (fun w : UpperEntries n => F (x, w)) :=
        (innerSL ℝ (T x)).continuous.measurable.comp hp
      change (∫ w, id (inner ℝ (T x) (Herm.ofPair w)) ∂ν) = 0
      rw [← integral_map hL.aemeasurable measurable_id.aestronglyMeasurable,
        map_scaled_goe_inner (T x) hs]
      exact integral_id_gaussianReal
    simp_rw [hInner, integral_zero]
  · exact integral_undef hF

/-- The exact second moment of one fresh GOE increment paired with a measurable test from the
state. Using a nonnegative integral allows arbitrary state laws and unbounded tests. -/
theorem lintegral_scaled_goe_inner_square_prod {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {T : X → Herm ℝ n} (hT : Measurable T) {s : ℝ} (hs : 0 ≤ s) :
    let ν := (goe n).map (fun w : UpperEntries n => Real.sqrt s • w)
    (∫⁻ p, ENNReal.ofReal ((inner ℝ (T p.1) (Herm.ofPair p.2))^2) ∂(μ.prod ν)) =
      ENNReal.ofReal (2*s / (n : ℝ)) * ∫⁻ x, ENNReal.ofReal (‖T x‖^2) ∂μ := by
  intro ν
  let a := 2*s / (n : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hp := Herm.measurable_ofPair (𝕜 := ℝ) n
  have hM : Measurable (fun p : X × UpperEntries n => ENNReal.ofReal ((inner ℝ (T p.1) (Herm.ofPair p.2))^2)) :=
    (((hT.comp measurable_fst).inner (hp.comp measurable_snd)).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hM.aemeasurable]
  have hInner (x : X) :
      (∫⁻ w, ENNReal.ofReal ((inner ℝ (T x) (Herm.ofPair w))^2) ∂ν) = ENNReal.ofReal (a * ‖T x‖^2) := by
    let g (z : ℝ) := ENNReal.ofReal (z^2)
    have hg : Measurable g := (measurable_id.pow_const 2).ennreal_ofReal
    have hL : Measurable (fun w : UpperEntries n => inner ℝ (T x) (Herm.ofPair w)) :=
      (innerSL ℝ (T x)).continuous.measurable.comp hp
    change (∫⁻ w, g (inner ℝ (T x) (Herm.ofPair w)) ∂ν) = _
    rw [← lintegral_map hg hL, map_scaled_goe_inner (T x) hs]
    let v := (a * ‖T x‖^2).toNNReal
    have hInt : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    change (∫⁻ z, ENNReal.ofReal (z^2) ∂gaussianReal 0 v) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun z => sq_nonneg z),
      integral_sq_gaussianReal_zero_mean]
    unfold v
    rw [Real.coe_toNNReal _ (mul_nonneg ha (sq_nonneg _))]
  calc
    _ = ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (‖T x‖^2) ∂μ :=
      lintegral_congr fun x => (hInner x).trans (ENNReal.ofReal_mul ha)
    _ = _ := lintegral_const_mul _ ((hT.norm.pow_const 2).ennreal_ofReal)

end LevyProbe
