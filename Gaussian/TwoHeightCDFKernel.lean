module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A two-height CDF kernel with cancellation of the linear Cauchy tail. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The Cauchy smoothing of the indicator of the nonpositive half-line. -/
def cauchyHalfLine (η d : ℝ) : ℝ :=
  1/2-Real.arctan (d/η)/Real.pi

/-- The two-height extrapolation of the half-line indicator. -/
def twoHeightHalfLine (η d : ℝ) : ℝ :=
  2*cauchyHalfLine η d-cauchyHalfLine (2*η) d

theorem twoHeightHalfLine_neg (η d : ℝ) :
    twoHeightHalfLine η (-d) = 1-twoHeightHalfLine η d := by
  unfold twoHeightHalfLine cauchyHalfLine
  simp only [neg_div, Real.arctan_neg]
  ring

private theorem arctan_sub_twice_eq (x : ℝ) (hx : 0 ≤ x) :
    2*Real.arctan x-Real.arctan (2*x) =
      Real.arctan (2*x^3/(1+3*x^2)) := by
  let v := x/(1+2*x^2)
  have hden : 0 < 1+2*x^2 := by positivity
  have hv : 0 ≤ v := div_nonneg hx hden.le
  have h₁ := Real.arctan_add (x := 2*x) (y := -x)
    (by nlinarith only [sq_nonneg x] : (2*x)*(-x) < 1)
  have h₂ := Real.arctan_add (x := x) (y := -v)
    (by nlinarith only [mul_nonneg hx hv] : x*(-v) < 1)
  have h₁arg : (2*x+-x)/(1-(2*x)*(-x)) = v := by
    congr 1 <;> ring
  have h₂arg : (x+-v)/(1-x*(-v)) = 2*x^3/(1+3*x^2) := by
    have hden₁ : 0 < 1-x*(-v) := by nlinarith only [mul_nonneg hx hv]
    have hden₂ : 0 < 1+3*x^2 := by positivity
    rw [div_eq_div_iff hden₁.ne' hden₂.ne']
    unfold v
    field_simp [hden.ne']
    <;> ring
  rw [h₁arg, Real.arctan_neg] at h₁
  rw [h₂arg, Real.arctan_neg] at h₂
  linarith only [h₁,h₂]

/-- On the right tail the two-height kernel is a single nonnegative arctangent
of a rational function cubic in the inverse distance. -/
theorem twoHeightHalfLine_eq_arctan_tail {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    twoHeightHalfLine η d =
      Real.arctan (2*(η/d)^3/(1+3*(η/d)^2))/Real.pi := by
  have h₁ := Real.arctan_inv_of_pos (div_pos hη hd)
  have h₂ := Real.arctan_inv_of_pos (div_pos (by positivity : 0 < 2*η) hd)
  rw [inv_div] at h₁ h₂
  unfold twoHeightHalfLine cauchyHalfLine
  rw [h₁,h₂,show (2*η)/d = 2*(η/d) by ring, ← arctan_sub_twice_eq _ (by positivity)]
  field_simp [Real.pi_pos.ne']
  <;> ring

private theorem twoHeightHalfLine_nonneg_le_half {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    0 ≤ twoHeightHalfLine η d ∧ twoHeightHalfLine η d ≤ 1/2 := by
  rw [twoHeightHalfLine_eq_arctan_tail hη hd]
  constructor
  · exact div_nonneg (Real.arctan_nonneg.mpr (by positivity)) Real.pi_pos.le
  · apply (div_le_iff₀ Real.pi_pos).2
    linarith only [Real.arctan_lt_pi_div_two (2*(η/d)^3/(1+3*(η/d)^2))]

/-- The pointwise error of the extrapolated indicator is controlled by the
Poisson kernel at the lower height. This estimate uses only one imaginary
trace, even for atoms far from the endpoint. -/
theorem abs_twoHeightHalfLine_sub_indicator_le_poisson {η d : ℝ} (hη : 0 < η) :
    |twoHeightHalfLine η d-(if d ≤ 0 then 1 else 0)| ≤ 4*η^2/(d^2+η^2) := by
  have hbound (t : ℝ) (ht : 0 < t) :
      twoHeightHalfLine η t ≤ 4*η^2/(t^2+η^2) := by
    by_cases hnear : t ≤ η
    · apply (twoHeightHalfLine_nonneg_le_half hη ht).2.trans
      apply (le_div_iff₀ (by positivity : 0 < t^2+η^2)).2
      have hsq := pow_le_pow_left₀ ht.le hnear 2
      nlinarith only [hsq,sq_nonneg η]
    · have hz₁ : (η/t) ≤ 1 := (div_le_one ht).2 (le_of_not_ge hnear)
      have harctan := Real.arctan_le_self
        (show 0 ≤ 2*(η/t)^3/(1+3*(η/t)^2) by positivity)
      rw [twoHeightHalfLine_eq_arctan_tail hη ht]
      calc
        _ ≤ (2*(η/t)^3/(1+3*(η/t)^2))/Real.pi :=
          div_le_div_of_nonneg_right harctan Real.pi_pos.le
        _ ≤ 2*(η/t)^3 := by
          apply (div_le_iff₀ Real.pi_pos).2
          have h := div_le_self (show 0 ≤ 2*(η/t)^3 by positivity)
            (show 1 ≤ 1+3*(η/t)^2 by nlinarith only [sq_nonneg (η/t)])
          exact h.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three]))
        _ ≤ 2*(η/t)^2 := by
          have h := mul_le_mul_of_nonneg_left hz₁ (sq_nonneg (η/t))
          nlinarith only [h]
        _ ≤ 4*η^2/(t^2+η^2) := by
          have htη : η^2 ≤ t^2 :=
            pow_le_pow_left₀ hη.le (le_of_not_ge hnear) 2
          rw [div_pow, ← mul_div_assoc]
          apply (div_le_div_iff₀ (sq_pos_of_pos ht) (by positivity)).2
          have hmul := mul_le_mul_of_nonneg_left htη (sq_nonneg η)
          nlinarith only [hmul]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have ht : 0 < -d := neg_pos.mpr hd
    have heq := twoHeightHalfLine_neg η (-d)
    rw [neg_neg] at heq
    rw [if_pos hd.le, heq, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (twoHeightHalfLine_nonneg_le_half hη ht).1]
    simpa only [neg_sq] using hbound (-d) ht
  · unfold twoHeightHalfLine cauchyHalfLine
    simp only [zero_div,Real.arctan_zero,sub_zero,le_refl,ite_true,zero_pow (by decide : 2 ≠ 0),
      zero_add]
    rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hη).ne']
    norm_num
  · rw [if_neg hd.not_ge, sub_zero, abs_of_nonneg (twoHeightHalfLine_nonneg_le_half hη hd).1]
    exact hbound d hd

end LevyProbe
