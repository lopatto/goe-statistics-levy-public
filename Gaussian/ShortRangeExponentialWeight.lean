module

public import Mathlib.Analysis.Complex.Exponential

/-! Exponential finite-speed weights cancel the inverse-squared gap in a short-range row. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the relative squared difference of two
exponential weights is quadratically small when the exponent difference is small. -/
theorem exponentialWeight_relativeDiff_le {u v : ℝ} (h : |v - u| ≤ 1) :
    (Real.exp v - Real.exp u)^2 / (Real.exp u * Real.exp v) ≤
      4 * Real.exp 1 * (v - u)^2 := by
  let d := v - u
  have hv : Real.exp v = Real.exp u * Real.exp d := by
    rw [← Real.exp_add]
    congr 1
    simp [d]
  have hEq : (Real.exp v - Real.exp u)^2 / (Real.exp u * Real.exp v) =
      (Real.exp d - 1)^2 * Real.exp (-d) := by
    rw [hv, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hsq : (Real.exp d - 1)^2 ≤ 4 * d^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (Real.exp d - 1)) (Real.abs_exp_sub_one_le h) 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh
  have hExp : Real.exp (-d) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp h).1)
  rw [hEq]
  calc
    _ ≤ (4 * d^2) * Real.exp 1 := mul_le_mul hsq hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- `universalityperturbation2`: the Dyson inverse-square gap is canceled by the
relative squared difference of the finite-speed weights. Only the number of
neighbors with nonconstant cutoff then enters the row bound. -/
theorem shortRange_exponentialWeightRow_le {ι : Type*} (J : Finset ι)
    (i : ι) (x ψ : ι → ℝ) (ν : ℝ) {N : ℝ} (hN : 0 < N)
    (hLip : ∀ j ∈ J, |ψ j - ψ i| ≤ |x j - x i|)
    (hSmall : ∀ j ∈ J, |ν * (ψ j - ψ i) / 2| ≤ 1) :
    let w (k : ι) := Real.exp (ν * ψ k / 2)
    (∑ j ∈ J, (N * (x j - x i)^2)⁻¹ * ((w j - w i)^2 / (w i * w j))) ≤
      J.card * (Real.exp 1 * ν^2 / N) := by
  intro w
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  have hArg : ν * ψ j / 2 - ν * ψ i / 2 = ν * (ψ j - ψ i) / 2 := by ring
  have hWeight := exponentialWeight_relativeDiff_le
    (u := ν * ψ i / 2) (v := ν * ψ j / 2) (hArg ▸ hSmall j hj)
  rw [hArg] at hWeight
  have hs := pow_le_pow_left₀ (abs_nonneg (ψ j - ψ i)) (hLip j hj) 2
  rw [sq_abs, sq_abs] at hs
  have hC : 0 ≤ Real.exp 1 * ν^2 := by positivity
  have hRatio : (w j - w i)^2 / (w i * w j) ≤ (Real.exp 1 * ν^2) * (x j - x i)^2 := by
    change (Real.exp (ν * ψ j / 2) - Real.exp (ν * ψ i / 2))^2 /
      (Real.exp (ν * ψ i / 2) * Real.exp (ν * ψ j / 2)) ≤ _
    calc
      _ ≤ 4 * Real.exp 1 * (ν * (ψ j - ψ i) / 2)^2 := hWeight
      _ = (Real.exp 1 * ν^2) * (ψ j - ψ i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hC
  by_cases hGap : x j - x i = 0
  · simpa only [hGap, zero_pow (by decide : 2 ≠ 0), mul_zero, inv_zero, zero_mul] using
      div_nonneg hC hN.le
  · calc
      _ ≤ (N * (x j - x i)^2)⁻¹ * ((Real.exp 1 * ν^2) * (x j - x i)^2) :=
        mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = _ := by field_simp [hN.ne', hGap]

end LevyProbe
