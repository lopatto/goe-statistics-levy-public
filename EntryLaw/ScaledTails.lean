module

public import Reduction.Ensembles

/-! Scaled entry tails, including the closed endpoint used by the removal cutoff. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `probabilityxij2`: the scaled closed tail equals the unscaled closed tail
at the inverse-scaled threshold. -/
theorem scaledEntryLaw_real_abs_ge_eq {α : ℝ} (law : EntryLaw α) (n : ℕ) (hn : 0 < n)
    (t : ℝ) :
    (scaledEntryLaw law n).real {y | t ≤ |y|} =
      law.joint.real {x | (n : ℝ) ^ (1 / α) * t ≤ |x.1 + x.2|} := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < (n : ℝ) ^ (-1 / α) := Real.rpow_pos_of_pos hn' _
  have hmul : (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ (1 / α) = 1 := by
    rw [← Real.rpow_add hn', show -1 / α + 1 / α = 0 by ring, Real.rpow_zero]
  have hm : Measurable (fun x : ℝ × ℝ => (n : ℝ) ^ (-1 / α) * (x.1 + x.2)) := by fun_prop
  have htail : MeasurableSet {y : ℝ | t ≤ |y|} :=
    measurableSet_le measurable_const (by fun_prop)
  unfold scaledEntryLaw
  simp only [Measure.real, Real.rpow_eq_pow, Measure.map_apply hm htail]
  congr 2
  ext x
  change t ≤ |(n : ℝ) ^ (-1 / α) * (x.1 + x.2)| ↔ (n : ℝ) ^ (1 / α) * t ≤ |x.1 + x.2|
  rw [abs_mul, abs_of_pos hs]
  conv_lhs =>
    lhs
    rw [← one_mul t, ← hmul, mul_assoc]
  exact mul_le_mul_iff_of_pos_left hs

/-- `probabilityxij2`: both scaled tails have the stated denominator uniformly
over positive sizes and nonnegative thresholds. -/
theorem scaledEntryLaw_tail_bounds {α : ℝ} (hα : 0 < α) (law : EntryLaw α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ), 0 < n → ∀ u : ℝ, 0 ≤ u →
      c₁ / ((n : ℝ) * u ^ α + 1) ≤ (scaledEntryLaw law n).real {y | u ≤ |y|} ∧
      (scaledEntryLaw law n).real {y | u ≤ |y|} ≤ c₂ / ((n : ℝ) * u ^ α + 1) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, ht⟩ := law.tails
  refine ⟨c₁ / 2 ^ α, 2 * c₂, by positivity, by positivity, ?_⟩
  intro n hn u hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v := (n : ℝ) ^ (1 / α) * u
  have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg hn'.le _) hu
  have hpow : v ^ α = (n : ℝ) * u ^ α := by
    dsimp only [v]
    rw [Real.mul_rpow (Real.rpow_nonneg hn'.le _) hu, ← Real.rpow_mul hn'.le,
      one_div_mul_cancel hα.ne', Real.rpow_one]
  have hden : 0 < (v + 1) ^ α := Real.rpow_pos_of_pos (by linarith) _
  have hden' : 0 < v ^ α + 1 := by positivity
  have hsmall : v ^ α + 1 ≤ 2 * (v + 1) ^ α := by
    have h₁ := Real.rpow_le_rpow hv (show v ≤ v + 1 by linarith) hα.le
    have h₂ := Real.one_le_rpow (show 1 ≤ v + 1 by linarith) hα.le
    linarith
  have hlarge : (v + 1) ^ α ≤ 2 ^ α * (v ^ α + 1) := by
    have h₁ : (v + 1) ^ α ≤ (2 * max v 1) ^ α := by
      apply Real.rpow_le_rpow (by linarith) _ hα.le
      linarith [le_max_left v 1, le_max_right v 1]
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (zero_le_one.trans (le_max_right v 1))] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total v 1 with h | h
    · rw [max_eq_right h, Real.one_rpow]
      linarith [Real.rpow_nonneg hv α]
    · rw [max_eq_left h]
      linarith
  have ht' := ht v hv
  rw [abs_of_nonneg hv] at ht'
  rw [scaledEntryLaw_real_abs_ge_eq law n hn, ← hpow]
  change c₁ / 2 ^ α / (v ^ α + 1) ≤ law.joint.real {x | v ≤ |x.1 + x.2|} ∧
    law.joint.real {x | v ≤ |x.1 + x.2|} ≤ 2 * c₂ / (v ^ α + 1)
  constructor
  · rw [div_div]
    exact (div_le_div_of_nonneg_left hc₁.le hden hlarge).trans ht'.1
  · refine ht'.2.trans ?_
    change c₂ / (v + 1) ^ α ≤ 2 * c₂ / (v ^ α + 1)
    rw [div_le_div_iff₀ hden hden']
    nlinarith [mul_le_mul_of_nonneg_left hsmall hc₂.le]

end LevyProbe
