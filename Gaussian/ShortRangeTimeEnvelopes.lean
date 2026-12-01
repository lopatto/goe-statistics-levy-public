module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrable positive-time comparison and martingale variance envelopes. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The integrable part of the short-range comparison drift contributes
at most twice the inverse square root of the lower smoothing scale. -/
theorem integral_rpow_neg_three_halves_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x^(-(3 / 2) : ℝ)) ≤ 2 * a^(-(1 / 2) : ℝ) := by
  have hN : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have h := integral_rpow (a := a) (b := b) (r := -(3/2 : ℝ)) (Or.inr ⟨by norm_num, hN⟩)
  rw [show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num] at h
  rw [h]
  have hB := Real.rpow_nonneg (ha.le.trans hab) (-(1 / 2) : ℝ)
  linarith only [hB]

/-- `universalityperturbation2`: the drift envelope in LSY v4 (3.114)
integrates with an inverse-square-root smoothing factor and a
logarithm of the time ratio (3.158). -/
theorem integral_shortRangeComparisonEnvelope_le {s₀ s₁ b A B : ℝ}
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hB : s₁ ≤ b) (hA : 0 ≤ A) (hC : 0 ≤ B) :
    (∫ t in s₁..b, (A * (t - s₁ + s₀)^(-(3 / 2) : ℝ) + B * (t - s₁ + s₀)⁻¹) / (t + s₁)) ≤
      (2 * A * s₀^(-(1 / 2) : ℝ) + B * Real.log ((b - s₁ + s₀) / s₀)) / s₁ := by
  let x (t : ℝ) := t - s₁ + s₀
  let f (t : ℝ) := A * x t^(-(3/2) : ℝ) + B * (x t)⁻¹
  have hTime (t : ℝ) (ht : t ∈ Icc s₁ b) : 0 < x t := by dsimp [x]; linarith only [ht.1, h₀]
  have hx : Continuous x := (continuous_id.sub continuous_const).add continuous_const
  have hf : ContinuousOn f (Icc s₁ b) := by
    unfold f
    exact (continuous_const.continuousOn.mul (hx.continuousOn.rpow_const fun t ht =>
      Or.inl (hTime t ht).ne')).add (continuous_const.continuousOn.mul
        (hx.continuousOn.inv₀ fun t ht => (hTime t ht).ne'))
  have hDen : ContinuousOn (fun t : ℝ => t + s₁) (Icc s₁ b) :=
    (continuous_id.add continuous_const).continuousOn
  have hPos (t : ℝ) (ht : t ∈ Icc s₁ b) : 0 < t + s₁ := by linarith only [ht.1, h₁]
  have hCont : ContinuousOn (fun t => f t / (t + s₁)) (Icc s₁ b) :=
    hf.div hDen fun t ht => (hPos t ht).ne'
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hB
    (ContinuousOn.intervalIntegrable_of_Icc hB hCont)
    (ContinuousOn.intervalIntegrable_of_Icc hB (hf.div continuousOn_const fun _ _ => h₁.ne'))
    (fun t ht => by
      have hN : 0 ≤ f t := add_nonneg (mul_nonneg hA (Real.rpow_nonneg (hTime t ht).le _))
        (mul_nonneg hC (inv_nonneg.mpr (hTime t ht).le))
      exact div_le_div_of_nonneg_left hN h₁ (by linarith only [ht.1, h₁]))
  simp only [Pi.div_apply] at hInt
  rw [intervalIntegral.integral_div] at hInt
  have hFst : IntervalIntegrable (fun t => A * x t^(-(3/2) : ℝ)) volume s₁ b :=
    ContinuousOn.intervalIntegrable_of_Icc hB (continuous_const.continuousOn.mul
      (hx.continuousOn.rpow_const fun t ht => Or.inl (hTime t ht).ne'))
  have hSnd : IntervalIntegrable (fun t => B * (x t)⁻¹) volume s₁ b :=
    ContinuousOn.intervalIntegrable_of_Icc hB (continuous_const.continuousOn.mul
      (hx.continuousOn.inv₀ fun t ht => (hTime t ht).ne'))
  have hShift (p : ℝ → ℝ) : (∫ t in s₁..b, p (x t)) = ∫ r in s₀..(b-s₁+s₀), p r := by
    have hEq (t : ℝ) : x t = t + (s₀ - s₁) := by dsimp [x]; ring
    simp_rw [hEq]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have hOrder : s₀ ≤ b - s₁ + s₀ := by linarith only [hB]
  have hp := integral_rpow_neg_three_halves_le h₀ hOrder
  have hLog : (∫ t in s₁..b, (x t)⁻¹) = Real.log ((b - s₁ + s₀) / s₀) := by
    rw [hShift (fun t => t⁻¹), integral_inv_of_pos h₀ (h₀.trans_le hOrder)]
  change (∫ t in s₁..b, f t / (t+s₁)) ≤ _
  refine hInt.trans (div_le_div_of_nonneg_right ?_ h₁.le)
  dsimp only [f]
  rw [intervalIntegral.integral_add hFst hSnd, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hShift (fun t => t^(-(3/2) : ℝ)), hLog]
  have h := mul_le_mul_of_nonneg_left hp hA
  linarith only [h]

/-- `universalityperturbation2`: integration of the quadratic-variation
profile on a later time interval gives the reciprocal smoothing time
appearing after taking a square root (LSY v4 (3.155)–(3.157)). -/
theorem integral_shortRangeBracketEnvelope_le {s₀ s₁ a b : ℝ}
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (ha : s₁ ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, ((t + s₁)^3)⁻¹ * ((t - s₁ + s₀)^2)⁻¹) ≤
      ((a + s₁)^3)⁻¹ * (a - s₁ + s₀)⁻¹ := by
  let x (t : ℝ) := t - s₁ + s₀
  let f (t : ℝ) := ((t + s₁)^3)⁻¹
  let F (t : ℝ) := ((x t)^2)⁻¹
  have hPos (t : ℝ) (ht : t ∈ Icc a b) : 0 < x t := by dsimp [x]; linarith only [ha, ht.1, h₀]
  have hf : ContinuousOn f (Icc a b) :=
    ((continuous_id.add continuous_const).pow 3).continuousOn.inv₀ fun t ht =>
      pow_ne_zero _ (by linarith only [ha, ht.1, h₁] : 0 < t + s₁).ne'
  have hF : ContinuousOn F (Icc a b) :=
    (((continuous_id.sub continuous_const).add continuous_const).pow 2).continuousOn.inv₀
      fun t ht => pow_ne_zero _ (hPos t ht).ne'
  have hAs : 0 < a + s₁ := by linarith only [ha, h₁]
  have hfa : 0 ≤ f a := by dsimp [f]; positivity
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) : f t * F t ≤ f a * F t := by
    have hT : 0 < t + s₁ := by linarith only [ha, ht.1, h₁]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg (x t)))
    exact (inv_le_inv₀ (pow_pos hT _) (pow_pos hAs _)).mpr
      (pow_le_pow_left₀ hAs.le (add_le_add ht.1 le_rfl) _)
  have hMain := intervalIntegral.integral_mono_on (μ := volume) hab
    (ContinuousOn.intervalIntegrable_of_Icc hab (hf.mul hF))
    (ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul hF)) hPoint
  have hAnti : ContinuousOn (fun t => -(x t)⁻¹) (Icc a b) :=
    (((continuous_id.sub continuous_const).add continuous_const).continuousOn.inv₀
      fun t ht => (hPos t ht).ne').neg
  have hDeriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun t => -(x t)⁻¹) (F t) t := by
    have hx : HasDerivAt x 1 t := by simpa [x] using ((hasDerivAt_id t).sub_const s₁).add_const s₀
    have h : HasDerivAt (fun r => (x r)⁻¹) (-(F t)) t := by
      simpa only [F, Function.comp_def, mul_one] using
        (hasDerivAt_inv (hPos t (Ioo_subset_Icc_self ht)).ne').comp t hx
    change HasDerivAt (-(fun r => (x r)⁻¹)) (F t) t
    simpa only [neg_neg] using h.neg
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAnti hDeriv
    (ContinuousOn.intervalIntegrable_of_Icc hab hF)
  have hSub : (∫ t in a..b, F t) ≤ (x a)⁻¹ := by
    rw [hIntegral]
    have h := inv_nonneg.mpr (hPos b ⟨hab, le_rfl⟩).le
    linarith only [h]
  simp only [Pi.mul_apply] at hMain
  rw [intervalIntegral.integral_const_mul] at hMain
  exact hMain.trans (mul_le_mul_of_nonneg_left hSub hfa)

end LevyProbe
