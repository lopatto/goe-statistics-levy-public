module

public import Comparison.ConditionalGaussianMoments
import Comparison.LabeledExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial tails at the manuscript Gaussian cutoff after label conditioning. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Nat

namespace LevyProbe

/-- The conditional probability of a large Gaussian coordinate is bounded by
any prescribed inverse power of the size, uniformly over all labels and sites. -/
theorem measureReal_conditionalLabelLaw_goe_cutoff_le {α : ℝ} (p : Cutoffs α)
    (D : ℝ) : ∃ C > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ (law : EntryLaw α)
      (label : UpperIndex n → Bool) (k : UpperIndex n),
      0 < jointWithGOE law n (labelClass p label) →
      (conditionalLabelLaw p law label).real {xw | (n : ℝ)^(-p.ρ) < |xw.2 k|} ≤
        C*(n : ℝ)^(-D) := by
  have hρ : 0 < 1-2*p.ρ := by
    linarith only [p.ρ_lt_ν, p.ν_lt_half]
  obtain ⟨r, hr⟩ := exists_nat_gt (D/(1-2*p.ρ))
  have hrD := (div_lt_iff₀ hρ).mp hr
  let C := (1+((2*r-1)‼ : ℝ))*(2 : ℝ)^r
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n hn law label k hp
  let N := (n : ℝ)
  let μ := conditionalLabelLaw p law label
  let _ : IsProbabilityMeasure μ := conditionalLabelLaw_probability p law label hp
  let b := N^(-p.ρ)
  let X (xw : UpperEntries n × UpperEntries n) := (xw.2 k)^(2*r)
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hb : 0 < b := Real.rpow_pos_of_pos hN₀ _
  have he : Even (2*r) := ⟨r, two_mul r⟩
  have hX₀ : ∀ xw, 0 ≤ X xw := fun xw => he.pow_nonneg (xw.2 k)
  have hi : Integrable X μ := integrable_conditionalLabelLaw_goe_pow p law label k hp (2*r)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hX₀) hi (b^(2*r))
  have hSub : {xw : UpperEntries n × UpperEntries n | b < |xw.2 k|} ⊆
      {xw | b^(2*r) ≤ X xw} := by
    intro xw hx
    change b < |xw.2 k| at hx
    change b^(2*r) ≤ (xw.2 k)^(2*r)
    calc
      _ ≤ |xw.2 k|^(2*r) := pow_le_pow_left₀ hb.le hx.le _
      _ = _ := he.pow_abs _
  have hmoment :
      (∫ xw, X xw ∂μ) ≤ ((2*r-1)‼ : ℝ)*(2/N)^r := by
    rw [integral_conditionalLabelLaw_goe_pow_even p law label k hp r]
    have hv : (goeCoordinateVariance k : ℝ) ≤ 2/N := by
      change (if k.1.1 = k.1.2 then (2 : ℝ) else 1)/N ≤ _
      exact div_le_div_of_nonneg_right (by split <;> norm_num) hN₀.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) hv _) (Nat.cast_nonneg _)
  have hScale : (2/N)^r / b^(2*r) = 2^r*N^((2*p.ρ-1)*r) := by
    have hB : b^(2*r) = N^(-p.ρ*(2*r)) := by
      dsimp [b]
      rw [← Real.rpow_natCast (N^(-p.ρ)) (2*r), ← Real.rpow_mul hN₀.le]
      push_cast
      ring_nf
    rw [hB, div_pow, ← Real.rpow_natCast N r, div_div, ← Real.rpow_add hN₀]
    have hExp : -(↑r + -p.ρ*(2*↑r)) = (2*p.ρ-1)*↑r := by ring
    have hInv : (N^(↑r + -p.ρ*(2*↑r) : ℝ))⁻¹ = N^((2*p.ρ-1)*r) := by
      rw [← Real.rpow_neg hN₀.le, hExp]
    rw [div_eq_mul_inv, hInv]
  calc
    _ ≤ μ.real {xw | b^(2*r) ≤ X xw} := measureReal_mono hSub
    _ ≤ (((2*r-1)‼ : ℝ)*(2/N)^r)/b^(2*r) := by
      apply (le_div_iff₀ (show 0 < b^(2*r) from pow_pos hb _)).2
      rw [mul_comm]
      exact hmark.trans hmoment
    _ = ((2*r-1)‼ : ℝ)*2^r*N^((2*p.ρ-1)*r) := by
      rw [mul_div_assoc, hScale, mul_assoc]
    _ ≤ C*N^(-D) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hN ?_)
        (Real.rpow_nonneg hN₀.le _) (by dsimp [C]; positivity)
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      · nlinarith only [hrD]

end LevyProbe
