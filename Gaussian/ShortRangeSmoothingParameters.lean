module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Optimizing the two smoothing times in LSY v4, Section 3.6. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- `universalityperturbation2`: the two parameter choices in LSY v4
(3.197)–(3.199) are expressed by the smaller exponent loss
`min (ω₁/10) (ωF/3)`. The optimized error inside the square root has
the stated inverse powers and the unchanged range term. -/
theorem shortRange_smoothing_parameter_bounds {N ω₁ ωF : ℝ}
    (hN : 1 < N) (hω₁ : 0 < ω₁) (hωF : 0 < ωF) :
    let q := min (ω₁/10) (ωF/3)
    let v := ω₁-q
    let t₁ := N^(ω₁-1)
    let s₁ := N^(v-1)
    let s₀ := N^(2*v/3-1)
    (N⁻¹ < s₀ ∧ s₀ < s₁ ∧ s₁ < t₁) ∧
      N*s₀ = (N*s₁)^(2/3 : ℝ) ∧
      (3*ω₁/10 ≤ ωF → N*s₁ = (N*t₁)^(9/10 : ℝ)) ∧
      (ωF ≤ 3*ω₁/10 → N*s₁ = N*t₁*N^(-ωF/3)) ∧
      ∀ ell : ℝ,
        (s₁/t₁)^2 + (N*t₁/ell)^4 + (t₁/s₁)*((N*s₀)^(-(1/2) : ℝ)+N^(-ωF)+s₀/s₁) ≤
          (N*t₁/ell)^4 + 3*(N*t₁)^(-(1/5) : ℝ) + 2*N^(-2*ωF/3) := by
  let q := min (ω₁/10) (ωF/3)
  let v := ω₁-q
  let t₁ := N^(ω₁-1)
  let s₁ := N^(v-1)
  let s₀ := N^(2*v/3-1)
  have hN' : 0 < N := zero_lt_one.trans hN
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hq₁ : q ≤ ω₁/10 := min_le_left _ _
  have hqF : q ≤ ωF/3 := min_le_right _ _
  have hv : 0 < v := by dsimp only [v]; linarith only [hω₁, hq₁]
  have hMul (z : ℝ) : N*N^(z-1) = N^z := calc
    _ = N^(1 : ℝ)*N^(z-1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hN', show (1 : ℝ)+(z-1) = z by ring]
  have htSize : N*t₁ = N^ω₁ := hMul _
  have hFirstSize : N*s₁ = N^v := hMul _
  have hZeroSize : N*s₀ = N^(2*v/3) := hMul _
  have hTimes : N⁻¹ < s₀ ∧ s₀ < s₁ ∧ s₁ < t₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith only [hv])
    · exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith only [hv])
    · exact Real.rpow_lt_rpow_of_exponent_lt hN (by dsimp only [v]; linarith only [hq])
  have hBalance : N*s₀ = (N*s₁)^(2/3 : ℝ) := by
    rw [hZeroSize, hFirstSize, ← Real.rpow_mul hN'.le]
    congr 1
    ring
  have hFirstCase (h : 3*ω₁/10 ≤ ωF) : N*s₁ = (N*t₁)^(9/10 : ℝ) := by
    have hWhich : q = ω₁/10 := min_eq_left (by linarith only [h])
    rw [hFirstSize, htSize, ← Real.rpow_mul hN'.le]
    congr 1
    dsimp only [v]
    rw [hWhich]
    ring
  have hSecondCase (h : ωF ≤ 3*ω₁/10) : N*s₁ = N*t₁*N^(-ωF/3) := by
    have hWhich : q = ωF/3 := min_eq_right (by linarith only [h])
    rw [hFirstSize, htSize, ← Real.rpow_add hN']
    congr 1
    dsimp only [v]
    rw [hWhich]
    ring
  refine ⟨hTimes, hBalance, hFirstCase, hSecondCase, ?_⟩
  intro ell
  have hRatio : s₁/t₁ = N^(-q) := by
    dsimp only [s₁, t₁]
    rw [← Real.rpow_sub hN']
    congr 1
    dsimp only [v]
    ring
  have hRatioSq : (s₁/t₁)^2 = N^(-2*q) := by
    rw [hRatio, pow_two, ← Real.rpow_add hN']
    congr 1
    ring
  have hInverseRatio : t₁/s₁ = N^q := by
    dsimp only [s₁, t₁]
    rw [← Real.rpow_sub hN']
    congr 1
    dsimp only [v]
    ring
  have hSmoothingRatio : s₀/s₁ = N^(-v/3) := by
    dsimp only [s₀, s₁]
    rw [← Real.rpow_sub hN']
    congr 1
    ring
  have hSmoothingRoot : (N*s₀)^(-(1/2) : ℝ) = N^(-v/3) := by
    rw [hZeroSize, ← Real.rpow_mul hN'.le]
    congr 1
    ring
  have hMixed : (t₁/s₁)*((N*s₀)^(-(1/2) : ℝ)+N^(-ωF)+s₀/s₁) =
      N^(q-ωF)+2*N^(q-v/3) := by
    rw [hInverseRatio, hSmoothingRoot, hSmoothingRatio, mul_add, mul_add]
    simp only [← Real.rpow_add hN', sub_eq_add_neg, neg_div]
    ring
  have hFirst : N^(-2*q) ≤ N^(-ω₁/5)+N^(-2*ωF/3) := by
    rcases le_total (ω₁/10) (ωF/3) with h | h
    · rw [show q = ω₁/10 from min_eq_left h,
        show -2*(ω₁/10) = -ω₁/5 by ring]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hN'.le _)
    · rw [show q = ωF/3 from min_eq_right h,
        show -2*(ωF/3) = -2*ωF/3 by ring]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hN'.le _)
  have hForcing : N^(q-ωF) ≤ N^(-2*ωF/3) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hqF])
  have hSmoothing : N^(q-v/3) ≤ N^(-ω₁/5) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by dsimp only [v]; linarith only [hq₁])
  have hTimePower : (N*t₁)^(-(1/5) : ℝ) = N^(-ω₁/5) := by
    rw [htSize, ← Real.rpow_mul hN'.le]
    congr 1
    ring
  rw [hRatioSq, hMixed, hTimePower]
  linarith only [hFirst, hForcing, hSmoothing]

end LevyProbe
