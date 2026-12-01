module

public import Gaussian.ShiftCompactPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrable derivative bounds for the compactified shift primitive. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The two product-rule estimates keep the primitive mass and the profile
slope visible, so each can be integrated on its natural scale. -/
theorem abs_compactCutoffShiftPrimitive_derivs_le {θ χ p : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hps : ContDiff ℝ ∞ p)
    (hθRange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp : Integrable p) (hp₀ : ∀ x, 0 ≤ p x) (hMass : (∫ x, p x) = 1) (x : ℝ) :
    |deriv (compactCutoffShiftPrimitive θ χ p) x| ≤ |deriv θ x|+p x ∧
      |deriv (deriv (compactCutoffShiftPrimitive θ χ p)) x| ≤
        |deriv (deriv θ) x|+(2*|deriv θ x| + |deriv χ x|)*p x+|deriv p x| := by
  let G := cutoffShiftPrimitive χ p
  have hG : |G x| ≤ 1 :=
    (abs_cutoffShiftPrimitive_le_integral_profile hχ.continuous.measurable hχRange hp hp₀ x).trans_eq hMass
  have hΘ : |θ x| ≤ 1 := by rw [abs_of_nonneg (hθRange x).1]; exact (hθRange x).2
  have hΧ : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχRange x).1]; exact (hχRange x).2
  have hCut {v : ℝ} : |χ x*v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hΧ
  have hCutP : |χ x*p x| ≤ p x := hCut.trans_eq (abs_of_nonneg (hp₀ x))
  have hOuter {v : ℝ} : |θ x*v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hΘ
  have hPrimitive {v : ℝ} : |v*G x| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hG
  constructor
  · rw [deriv_compactCutoffShiftPrimitive (contDiff_infty_iff_deriv.mp hθ).1 hχ.continuous hps.continuous]
    exact (abs_add_le _ _).trans (add_le_add hPrimitive (hOuter.trans hCutP))
  · rw [deriv_deriv_compactCutoffShiftPrimitive hθ hχ hps]
    have hMid : |2*deriv θ x*(χ x*p x)| ≤ 2*|deriv θ x| * p x := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← abs_mul]
      exact hCutP
    have hInside : |deriv χ x*p x+χ x*deriv p x| ≤ |deriv χ x| * p x+|deriv p x| := by
      exact (abs_add_le _ _).trans
        (add_le_add (by rw [abs_mul, abs_of_nonneg (hp₀ x)]) hCut)
    calc
      _ ≤ (|deriv (deriv θ) x*G x| + |2*deriv θ x*(χ x*p x)|)+
          |θ x*(deriv χ x*p x+χ x*deriv p x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hPrimitive hMid) (hOuter.trans hInside)).trans_eq (by ring)

/-- `universalityperturbation2`: for a fixed distant cutoff, the compactified
primitive and its first derivative have bounded L¹ mass, and the second
derivative costs only the L¹ slope of the heat profile and the inner cutoff scale. -/
theorem integral_abs_compactCutoffShiftPrimitive_derivs_le {θ χ p : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hps : ContDiff ℝ ∞ p) (hθc : HasCompactSupport θ)
    (hθRange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp : Integrable p) (hp₀ : ∀ x, 0 ≤ p x) (hMass : (∫ x, p x) = 1) (hp' : Integrable (deriv p))
    {T₁ K : ℝ} (hT₁ : ∀ x, |deriv θ x| ≤ T₁) (hK : ∀ x, |deriv χ x| ≤ K) :
    let f := compactCutoffShiftPrimitive θ χ p
    (∫ x, |f x|) ≤ (∫ x, |θ x|) ∧
      (∫ x, |deriv f x|) ≤ (∫ x, |deriv θ x|)+1 ∧
      (∫ x, |deriv (deriv f) x|) ≤ (∫ x, |deriv (deriv θ) x|)+(2*T₁+K)+(∫ x, |deriv p x|) := by
  intro f
  have hf := contDiff_compactCutoffShiftPrimitive hθ hχ hps
  have hfc := hasCompactSupport_compactCutoffShiftPrimitive hθc χ p
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hθ₁ := (contDiff_infty_iff_deriv.mp hθ).2
  have hθ₂ := (contDiff_infty_iff_deriv.mp hθ₁).2
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hf₁I : Integrable (deriv f) := hf₁.continuous.integrable_of_hasCompactSupport hfc.deriv
  have hf₂I : Integrable (deriv (deriv f)) := hf₂.continuous.integrable_of_hasCompactSupport hfc.deriv.deriv
  have hθI : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθ₁I : Integrable (deriv θ) := hθ₁.continuous.integrable_of_hasCompactSupport hθc.deriv
  have hθ₂I : Integrable (deriv (deriv θ)) := hθ₂.continuous.integrable_of_hasCompactSupport hθc.deriv.deriv
  have hDerivs := abs_compactCutoffShiftPrimitive_derivs_le hθ hχ hps hθRange hχRange hp hp₀ hMass
  refine ⟨?_, ?_, ?_⟩
  · apply integral_mono hfI.abs hθI.abs
    intro x
    have hG := (abs_cutoffShiftPrimitive_le_integral_profile hχ.continuous.measurable hχRange hp hp₀ x).trans_eq hMass
    change |θ x*cutoffShiftPrimitive χ p x| ≤ |θ x|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hG
  · refine (integral_mono hf₁I.abs (hθ₁I.abs.add hp) (fun x => (hDerivs x).1)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hθ₁I.abs hp, hMass]
  · have hPInt := hp.const_mul (2*T₁+K)
    have hPi : Integrable (fun x => |deriv (deriv θ) x|+(2*T₁+K)*p x) := hθ₂I.abs.add hPInt
    refine (integral_mono hf₂I.abs (hPi.add hp'.abs) (fun x => ?_)).trans_eq ?_
    · refine (hDerivs x).2.trans ?_
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (hT₁ x) (by norm_num)) (hK x)) (hp₀ x))) le_rfl
    · simp only [Pi.add_apply]
      rw [integral_add hPi hp'.abs, integral_add hθ₂I.abs hPInt,
        integral_const_mul, hMass, mul_one]

end LevyProbe
