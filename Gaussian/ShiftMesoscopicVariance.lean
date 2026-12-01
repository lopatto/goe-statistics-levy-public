module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The positive logarithmic divergence of the difference-quotient variance in LSY v4, (6.8). -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped NNReal

namespace LevyProbe

/-- Squared difference quotient of a real test. Its value on the diagonal is zero. -/
def mesoscopicDifferenceQuotientSq (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((f x - f y) / (x - y)) ^ 2

/-- The unweighted two-point variance integral on the centered interval of radius `T`. -/
def mesoscopicDifferenceEnergy (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x in Icc (-T) T, ∫ y in Icc (-T) T, mesoscopicDifferenceQuotientSq f x y

theorem measurable_mesoscopicDifferenceQuotientSq {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (mesoscopicDifferenceQuotientSq f)) := by
  exact (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)).pow_const _

theorem mesoscopicDifferenceQuotientSq_le {f : ℝ → ℝ} {K : ℝ≥0} {A : Set ℝ}
    (hLip : LipschitzOnWith K f A) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    mesoscopicDifferenceQuotientSq f x y ≤ (K : ℝ)^2 := by
  by_cases heq : x = y
  · subst y
    simp only [mesoscopicDifferenceQuotientSq, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · have hDist := hLip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq] at hDist
    have hdiv : |(f x - f y) / (x - y)| ≤ (K : ℝ) := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))]
      exact hDist
    have hh := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    simpa only [sq_abs, mesoscopicDifferenceQuotientSq] using hh

theorem integrableOn_mesoscopicDifferenceQuotientSq {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} {T x : ℝ} (hLip : LipschitzOnWith K f (Icc (-T) T)) (hx : x ∈ Icc (-T) T) :
    IntegrableOn (mesoscopicDifferenceQuotientSq f x) (Icc (-T) T) := by
  have hConst : IntegrableOn (fun _ : ℝ => (K : ℝ)^2) (Icc (-T) T) :=
    integrableOn_const (isCompact_Icc : IsCompact (Icc (-T) T)).measure_lt_top.ne
  have hMeas := (measurable_mesoscopicDifferenceQuotientSq hf).comp
    (measurable_const.prodMk measurable_id : Measurable (fun y : ℝ => (x, y)))
  refine hConst.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mesoscopicDifferenceQuotientSq_le hLip hx hy

theorem integrableOn_mesoscopicDifferenceEnergy_integrand {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} {T : ℝ} (hLip : LipschitzOnWith K f (Icc (-T) T)) :
    IntegrableOn (fun x => ∫ y in Icc (-T) T, mesoscopicDifferenceQuotientSq f x y) (Icc (-T) T) := by
  let A := Icc (-T) T
  let μ := (volume : Measure ℝ).restrict A
  have hA : IsCompact A := isCompact_Icc
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  let g (x : ℝ) := ∫ y, mesoscopicDifferenceQuotientSq f x y ∂μ
  have hGm : StronglyMeasurable g :=
    (measurable_mesoscopicDifferenceQuotientSq hf).stronglyMeasurable.integral_prod_right
  let D := (K : ℝ)^2 * (volume : Measure ℝ).real A
  have hD : IntegrableOn (fun _ : ℝ => D) A := integrableOn_const hA.measure_lt_top.ne
  refine hD.mono' hGm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hG₀ : 0 ≤ g x := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hG₀]
  have hF := integrableOn_mesoscopicDifferenceQuotientSq hf hLip hx
  have hC : IntegrableOn (fun _ : ℝ => (K : ℝ)^2) A := integrableOn_const hA.measure_lt_top.ne
  calc
    g x ≤ ∫ y in A, (K : ℝ)^2 :=
      setIntegral_mono_on hF hC measurableSet_Icc (fun y hy => mesoscopicDifferenceQuotientSq_le hLip hx hy)
    _ = D := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- `universalityperturbation2`: a fixed jump between the negative and positive sides forces
a logarithmic variance lower bound. On the rectangle with `x ≥ ℓ` and `-2x ≤ y ≤ -x`,
the denominator is positive and at most `3x`. Integrating the resulting `1 / x` gives the
logarithm with an explicit constant. -/
theorem mesoscopicDifferenceEnergy_log_lower {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} {T ℓ d : ℝ} (hℓ : 0 < ℓ) (hT : 2 * ℓ ≤ T) (hd : 0 ≤ d)
    (hLip : LipschitzOnWith K f (Icc (-T) T))
    (hJump : ∀ x ∈ Icc ℓ T, ∀ y ∈ Icc (-T) (-ℓ), d ≤ f x - f y) :
    (d / 3) ^ 2 * Real.log (T / (2 * ℓ)) ≤ mesoscopicDifferenceEnergy f T := by
  let A := Icc (-T) T
  let B := Icc ℓ (T / 2)
  let D := (d / 3)^2
  let g (x : ℝ) := ∫ y in A, mesoscopicDifferenceQuotientSq f x y
  have hT₀ : 0 < T := by linarith
  have hBsub (x : ℝ) (hx : x ∈ B) : x ∈ A := by
    have h₀ : ℓ ≤ x := hx.1
    have h₁ : x ≤ T / 2 := hx.2
    exact ⟨by linarith, by linarith⟩
  have hg : IntegrableOn g A := integrableOn_mesoscopicDifferenceEnergy_integrand hf hLip
  have hg₀ (x : ℝ) : 0 ≤ g x := integral_nonneg fun _ => sq_nonneg _
  have hPoint (x : ℝ) (hx : x ∈ B) : D * x⁻¹ ≤ g x := by
    have hx₀ : 0 < x := hℓ.trans_le hx.1
    let I := Icc (-2 * x) (-x)
    have hSub (y : ℝ) (hy : y ∈ I) : y ∈ Icc (-T) (-ℓ) := by
      have h₀ : -2 * x ≤ y := hy.1
      have h₁ : y ≤ -x := hy.2
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hSubA (y : ℝ) (hy : y ∈ I) : y ∈ A :=
      ⟨(hSub y hy).1, (hSub y hy).2.trans (by linarith)⟩
    have hG (y : ℝ) (hy : y ∈ I) : D / x^2 ≤ mesoscopicDifferenceQuotientSq f x y := by
      have hden : 0 < x - y := by linarith [hy.2]
      have hdenle : x - y ≤ 3 * x := by linarith [hy.1]
      have hJ := hJump x ⟨hx.1, (hBsub x hx).2⟩ y (hSub y hy)
      have hQuot : d / (3 * x) ≤ (f x - f y) / (x - y) :=
        (div_le_div_of_nonneg_left hd hden hdenle).trans
          (div_le_div_of_nonneg_right hJ hden.le)
      have hS := pow_le_pow_left₀ (div_nonneg hd (by positivity)) hQuot 2
      have hEq : (d / (3 * x))^2 = D / x^2 := by unfold D; field_simp [hx₀.ne'] <;> ring
      rw [← hEq]
      exact hS
    have hDx : IntegrableOn (fun _ : ℝ => D / x^2) I :=
      integrableOn_const (isCompact_Icc : IsCompact I).measure_lt_top.ne
    have hGx := integrableOn_mesoscopicDifferenceQuotientSq hf hLip (hBsub x hx)
    calc
      D * x⁻¹ = ∫ y in I, D / x^2 := by
        rw [setIntegral_const, smul_eq_mul]
        unfold I
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ -x - (-2 * x))]
        field_simp [hx₀.ne']
        ring
      _ ≤ ∫ y in I, mesoscopicDifferenceQuotientSq f x y :=
        setIntegral_mono_on hDx (hGx.mono_set (fun y hy => hSubA y hy)) measurableSet_Icc hG
      _ ≤ g x := setIntegral_mono_set hGx (ae_of_all _ (fun _ => sq_nonneg _))
        (ae_of_all _ hSubA)
  have hInvC : ContinuousOn (fun x : ℝ => x⁻¹) B :=
    continuousOn_id.inv₀ (fun _ hx => (hℓ.trans_le (show ℓ ≤ _ from hx.1)).ne')
  have hInvI : IntegrableOn (fun x : ℝ => D * x⁻¹) B := hInvC.integrableOn_Icc.const_mul D
  have hLog : (∫ x in B, D * x⁻¹) = D * Real.log (T / (2 * ℓ)) := by
    unfold B
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : ℓ ≤ T / 2),
      intervalIntegral.integral_const_mul, integral_inv_of_pos hℓ (by positivity)]
    congr 2
    ring
  change D * Real.log (T / (2 * ℓ)) ≤ ∫ x in A, g x
  rw [← hLog]
  exact (setIntegral_mono_on hInvI (hg.mono_set hBsub) measurableSet_Icc hPoint).trans
    (setIntegral_mono_set hg (ae_of_all _ hg₀) (ae_of_all _ hBsub))

end LevyProbe
