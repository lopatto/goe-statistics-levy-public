module

public import Gaussian.ShiftCompactPrimitiveBounds
public import Gaussian.TruncatedCauchyLabelDerivativeL1
public import Gaussian.TruncatedCauchyLabelPrimitive

/-! The compactified LSY shift test has its actual required norm scales. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the compactified shift test on the actual
normalized heat profile has bounded mass and first L¹ derivative, a first
pointwise derivative and second L¹ derivative of size `1/t`, and a second
pointwise derivative of size `1/t²`. The outer cutoff is fixed, while the
allowed inner cutoff slope is `K/t`. -/
theorem exists_compactCutoffShiftPrimitive_label_norm_bounds {density : ℝ≥0}
    (hDensity : 0 < density) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθRange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {T₁ T₂ K : ℝ}
    (hT₁ : ∀ x, |deriv θ x| ≤ T₁) (hT₂ : ∀ x, |deriv (deriv θ) x| ≤ T₂) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (time cutoff : ℝ≥0) (χ : ℝ → ℝ), 0 < time → time ≤ 1 → time ≤ cutoff →
        ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        (∀ x, |deriv χ x| ≤ K/(time : ℝ)) →
        let f := compactCutoffShiftPrimitive θ χ (truncatedCauchyLabelDensity time density cutoff)
        (∫ x, |f x|) ≤ (∫ x, |θ x|) ∧
        (∫ x, |deriv f x|) ≤ (∫ x, |deriv θ x|)+1 ∧
        (∫ x, |deriv (deriv f) x|) ≤
          ((∫ x, |deriv (deriv θ) x|)+2*T₁+K+Real.pi*C₁)/(time : ℝ) ∧
        (∀ x, |deriv f x| ≤ (T₁+C₀)/(time : ℝ)) ∧
        (∀ x, |deriv (deriv f) x| ≤ (T₂+(2*T₁+K)*C₀+C₁)/(time : ℝ)^2) := by
  obtain ⟨C₀, _, hC₀, _, hS⟩ := exists_truncatedCauchyLabelCutoffSlope_bounds hDensity
  obtain ⟨C₁, hC₁, hP'⟩ := exists_truncatedCauchyLabelDensity_deriv_L1_sup hDensity
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro time cutoff χ hTime hOne hTimeCutoff hχ hχRange hK f
  let t : ℝ := time
  let p := truncatedCauchyLabelDensity time density cutoff
  have ht : 0 < t := hTime
  have ht₁ : t ≤ 1 := hOne
  have ht₂ : t^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.le ht₁ 2
  have hT₁₀ : 0 ≤ T₁ := (abs_nonneg _).trans (hT₁ 0)
  have hT₂₀ : 0 ≤ T₂ := (abs_nonneg _).trans (hT₂ 0)
  have hCutoff := hTime.trans_le hTimeCutoff
  obtain ⟨hp₀, hp, hpMass⟩ := truncatedCauchyLabelDensity_mass hTime hDensity hCutoff
  have hps : ContDiff ℝ ∞ p := contDiff_truncatedCauchyLabelDensity hTime hDensity hCutoff
  obtain ⟨hpInt, hpL1, hpSup⟩ := hP' time cutoff hTime hTimeCutoff
  have hP0 (x : ℝ) : p x ≤ C₀/t := by
    have hConst : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) :=
      LipschitzWith.of_dist_le_mul (fun _ _ => by simp)
    have h := (hS time cutoff (fun _ => 1) 0 hTime hTimeCutoff hConst (fun _ => by simp)).1 x
    simpa only [p, one_mul, abs_of_nonneg (hp₀ x)] using h
  obtain ⟨hMass, hFirst, hSecond⟩ := integral_abs_compactCutoffShiftPrimitive_derivs_le hθ hχ hps
    hθc hθRange hχRange hp hp₀ hpMass hpInt hT₁ hK
  have hDerivs := abs_compactCutoffShiftPrimitive_derivs_le hθ hχ hps hθRange hχRange hp hp₀ hpMass
  refine ⟨hMass, hFirst, ?_, ?_, ?_⟩
  · let L := ∫ x, |deriv (deriv θ) x|
    have hL : 0 ≤ L := integral_nonneg (fun _ => abs_nonneg _)
    calc
      _ ≤ L+(2*T₁+K/t)+(Real.pi*C₁)/t := hSecond.trans (add_le_add le_rfl hpL1)
      _ ≤ (L+2*T₁+K+Real.pi*C₁)/t := by
        apply (le_div_iff₀ ht).mpr
        calc
          _ = (L+2*T₁)*t+K+Real.pi*C₁ := by field_simp [ht.ne']; ring
          _ ≤ _ := add_le_add (add_le_add (mul_le_of_le_one_right (by positivity) ht₁) le_rfl) le_rfl
  · intro x
    refine (hDerivs x).1.trans ?_
    refine (add_le_add (hT₁ x) (hP0 x)).trans ?_
    apply (le_div_iff₀ ht).mpr
    calc
      _ = T₁*t+C₀ := by field_simp [ht.ne']
      _ ≤ _ := add_le_add (mul_le_of_le_one_right hT₁₀ ht₁) le_rfl
  · intro x
    have hK₀ : 0 ≤ K/t := (abs_nonneg _).trans (hK x)
    have hA₀ : 0 ≤ 2*T₁+K/t := by positivity
    refine (hDerivs x).2.trans ?_
    refine (add_le_add (add_le_add (hT₂ x) (mul_le_mul
      (add_le_add (mul_le_mul_of_nonneg_left (hT₁ x) (by norm_num)) (hK x))
      (hP0 x) (hp₀ x) hA₀)) (hpSup x)).trans ?_
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    calc
      _ = T₂*t^2+(2*T₁*t+K)*C₀+C₁ := by field_simp [ht.ne']; ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_of_le_one_right hT₂₀ ht₂)
        (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right (by positivity) ht₁) le_rfl)
          hC₀.le)) le_rfl

end LevyProbe
