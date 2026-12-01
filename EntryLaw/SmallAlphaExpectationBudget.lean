module

public import EntryLaw.SmallAlphaMomentInputs

/-! Numerical bounds shared by scalar and angular cavity comparisons. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The error scale `(N η²)^(-α/8)` is uniformly bounded below by a fixed
power of N in any fixed bounded-height rectangle. -/
theorem smallAlpha_perturbation_error_ge {α η η₀ : ℝ} (hα : 0 < α) (hη : 0 < η)
    (_hη₀ : 0 < η₀) (hHt : η ≤ η₀) {N : ℕ} (hN : 0 < N) :
    (η₀^2)^(-α/8)*(N : ℝ)^(-(α/8)) ≤ ((N : ℝ)*η^2)^(-α/8) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hProd : (N : ℝ)*η^2 ≤ (N : ℝ)*η₀^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hHt _) hN'.le
  have hPow := Real.rpow_le_rpow_of_nonpos (mul_pos hN' (sq_pos_of_pos hη)) hProd
    (show -α/8 ≤ 0 by linarith)
  rw [Real.mul_rpow hN'.le (sq_nonneg _), mul_comm, neg_div] at hPow
  simpa only [neg_div] using hPow

/-- Both small-energy cavity perturbations fit the good/bad expectation estimate
with the exact error rates, for every nonnegative power and test constants. -/
theorem eventually_smallAlpha_cavity_expectationBudget {α s ε k a b : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N) (E η : ℝ), 0 < η → η ≤ ε⁻¹ →
      (N : ℝ)^(ε-s/α) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let P := coupledUpperPairs law N
      let D := singleCavityDenominators p i E η
      ∃ ℓ v₁ v₂ : ℝ, 0 < ℓ ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
        let G := cavityDenominatorsGood p ∅ i E η ℓ
        a*ℓ^(-k-1)*v₁ + 2*b*ℓ^(-k)*P.real {x | v₁ ≤ ‖(D x).2.2-(D x).1‖} +
          2*b*η^(-k)*P.real Gᶜ ≤ K*(Real.log N)^K*((N : ℝ)*η^2)^(-α/8) ∧
        a*ℓ^(-k-1)*v₂ + 2*b*ℓ^(-k)*P.real {x | v₂ ≤ ‖(D x).1-(D x).2.1‖} +
          2*b*η^(-k)*P.real Gᶜ ≤ K*(Real.log N)^K*(N : ℝ)^(-4*removalComparisonExponent p) := by
  let η₀ := ε⁻¹
  let θ := removalComparisonExponent p
  let d := (η₀^2)^(-α/8)
  let V₂ := 1+Real.sqrt ε⁻¹
  have hη₀ : 0 < η₀ := inv_pos.mpr hε.1
  have hθ : 0 < θ := removalComparisonExponent_pos hα p
  have hd : 0 < d := Real.rpow_pos_of_pos (sq_pos_of_pos hη₀) _
  have hV₂ : 0 ≤ V₂ := by dsimp only [V₂]; positivity
  obtain ⟨C,hC,hDenoms⟩ := eventually_smallAlpha_cavity_tails_and_max hα hs hε p law
  obtain ⟨V₁,hV₁,hT⟩ := measureReal_paired_singleSite_error_le_smallAlpha_scale hα hη₀ p law
  have hC₀ : 0 < C := zero_lt_one.trans hC
  obtain ⟨K₁,hK₁,hBudget₁⟩ := eventually_inverseCavityExpectation_budget (k := k) (C := C)
    (A := a) (B := b) (V := V₁) (Q := 3*C) (d := d) (m := α/8) hk hC₀ ha
    hb hV₁.le (by positivity) hd (by linarith [hα.1])
  obtain ⟨K₂,hK₂,hBudget₂⟩ := eventually_inverseCavityExpectation_budget (k := k) (C := C)
    (A := a) (B := b) (V := V₂) (Q := 3*C) (d := 1) (m := 4*θ) hk hC₀ ha
    hb hV₂ (by positivity) zero_lt_one (by positivity)
  let K := max K₁ K₂
  have hK : 0 < K := hK₁.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [hDenoms,hBudget₁,hBudget₂,eventually_measureReal_paired_removedStable_le_smallAlpha_scale hα hε.1 p law,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hDenoms hBudget₁ hBudget₂ hS hLog hN
  intro i j E η hη hHt hHeight hMean hSecond P D
  let ℓ := 1/(C*(Real.log N)^C)
  let G := cavityDenominatorsGood p ∅ i E η ℓ
  let e₁ := ((N : ℝ)*η^2)^(-α/8)
  let e₂ := (N : ℝ)^(-4*θ)
  let v₁ := V₁*((N : ℝ)*η^2)^(-(1/4 : ℝ))
  let v₂ := e₂
  have hN₀ : 0 < N := Nat.succ_le_iff.mp hN
  have hLog' : 1 ≤ Real.log N := hLog
  have hLog₀ := zero_lt_one.trans_le hLog'
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hHeight' := inverse_sqrt_le_of_smallAlpha_height hα.1 hs.2 hε.1 hN₀ hHeight
  have hD := (hDenoms j E η hη hHeight hMean hSecond).1 i
  have hQ : P.real Gᶜ ≤ (3*C)*Real.exp (-(Real.log N)^2/C) := by
    have h := measureReal_bad_single_cavityDenominators_le p law i E η ℓ hη
      (by simpa only [ℓ,one_div] using hD.1.le) (by simpa only [ℓ,one_div] using hD.2.1.le)
      (by simpa only [ℓ,one_div] using hD.2.2.le)
    exact h.trans_eq (by ring)
  have hv₁ : 0 ≤ v₁ := by dsimp only [v₁]; positivity
  have hv₂ : 0 ≤ v₂ := by dsimp only [v₂,e₂]; positivity
  have hErr₁ : P.real {x | v₁ ≤ ‖(D x).2.2-(D x).1‖} ≤ V₁*e₁ ∧ v₁ ≤ V₁*e₁ := by
    have h := hT N hN₀ i E η hη hHt hHeight'
    simpa only [D,singleCavityDenominators,norm_cavityDenominator_sub_eq, sub_sub_cancel_left,norm_neg] using h
  have hErr₂ : P.real {x | v₂ ≤ ‖(D x).1-(D x).2.1‖} ≤ V₂*e₂ := by
    simpa only [D,singleCavityDenominators,norm_cavityDenominator_sub_eq] using hS i j E η hη hHeight' hSecond
  have hW₁ : d*(N : ℝ)^(-(α/8)) ≤ e₁ := smallAlpha_perturbation_error_ge hα.1 hη hη₀ hHt hN₀
  have hW₂ : 1*(N : ℝ)^(-(4*θ)) ≤ e₂ := by simp [e₂,neg_mul]
  have hR₁ : 0 ≤ e₁ := by dsimp only [e₁]; positivity
  have hR₂ : 0 ≤ e₂ := by dsimp only [e₂]; positivity
  have hScale {c w : ℝ} (hCK : c ≤ K) (hw : 0 ≤ w) :
      c*(Real.log N)^c*w ≤ K*(Real.log N)^K*w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hCK (Real.rpow_le_rpow_of_exponent_le hLog' hCK) (by positivity) hK.le) hw
  have hV : v₂ ≤ V₂*e₂ := by
    dsimp only [v₂,V₂]
    exact le_mul_of_one_le_left hR₂ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine ⟨ℓ,v₁,v₂,hℓ,hv₁,hv₂,?_⟩
  exact ⟨(hBudget₁ η hη hHeight' e₁ v₁ _ _ hW₁ hErr₁.2 hErr₁.1 hQ).trans (hScale (le_max_left _ _) hR₁),
    (hBudget₂ η hη hHeight' e₂ v₂ _ _ hW₂ hV hErr₂ hQ).trans (hScale (le_max_right _ _) hR₂)⟩

end LevyProbe
