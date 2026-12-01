module

public import Gaussian.SchurFluctuationAveragingArbitrary
public import Gaussian.SchurFluctuationAveragingCorrelationGood

/-! The native weak diagonal and linear Ward events give the arbitrary-order
mixed deletion bound pointwise. -/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace LevyProbe

/-- At any matrix satisfying the relative weak diagonal and linear Gaussian
row tests, mixed deletion gains hold at every fixed order allowed by the
cardinality budget. -/
theorem norm_alternatingSchurCoefficient_le_of_gaussianLinearWardGood {n : ℕ}
    (u y : UpperEntries n) {s E η c L : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hc : 0 < c) (hL : 0 ≤ L) (z : ℂ) (hz : 0 < z.im) (hsz : c*s ≤ z.im)
    (m : ℕ) (i : Fin n) (S T : Finset (Fin n))
    (hS : (insert i S).card ≤ m) (hTcard : T.card ≤ m)
    (hTS : Disjoint T S) (hiT : i ∉ T) (hT : T.Nonempty) :
    let d := fun i => symmetricFill u i i
    let g := inversePole d z
    let ϕ := Real.sqrt (256*L^2/c/((n : ℝ)*η))
    8*(m : ℝ)*ϕ ≤ 1 → 8*(m : ℝ)*ϕ^2 ≤ 1/4 →
    (∀ a, ‖diagonalResolvent y a E η-g a‖ ≤ (g a).im/4) →
    2*(16*L^2*s/((n : ℝ)*η))/z.im ≤ 1/2 →
    y ∈ gaussianLinearWardGood s E η L →
    ‖alternatingSchurCoefficient y i S T E η‖ ≤
      2^(T.card+1)*(T.card : ℝ)^(T.card+1)*(4*ϕ)^(T.card-1)/η := by
  intro d g ϕ hSmall₁ hSmall₂ hDiag hAbsorb hGood
  have hϕ : 0 ≤ ϕ := Real.sqrt_nonneg _
  have hC : (T.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hTcard
  have hBudget : (T.card : ℝ)*(4*ϕ) ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 4*ϕ)
    nlinarith only [h,hSmall₁]
  have hCorr := norm_excludedSchurCoefficient_corr_le_of_gaussianLinearWardGood
    u y hs hη hc hL z hz hsz m i S hS hSmall₁ hSmall₂ hDiag hAbsorb hGood
  apply norm_alternatingSchurCoefficient_le_of_correlations y i S T hTS hiT hT E η hη
    (θ := 4*ϕ) (by positivity) hBudget
  intro j k hj hk hjk
  exact hCorr j k hjk
    (fun h => Finset.disjoint_left.mp hTS hj h)
    (fun h => Finset.disjoint_left.mp hTS hk h)

/-- The pointwise mixed gain in a uniform envelope over all nonzero
deletion orders up to the fixed moment budget. -/
theorem norm_alternatingSchurCoefficient_le_scaled_of_gaussianLinearWardGood {n : ℕ}
    (u y : UpperEntries n) {s E η c L : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hL : 1 ≤ L) (z : ℂ) (hz : 0 < z.im) (hsz : c*s ≤ z.im)
    (m : ℕ) (i : Fin n) (S T : Finset (Fin n))
    (hS : (insert i S).card ≤ m) (hTcard : T.card ≤ m)
    (hTS : Disjoint T S) (hiT : i ∉ T) (hT : T.Nonempty) :
    let d := fun i => symmetricFill u i i
    let g := inversePole d z
    let ϕ := Real.sqrt (256*L^2/c/((n : ℝ)*η))
    8*(m : ℝ)*ϕ ≤ 1 → 8*(m : ℝ)*ϕ^2 ≤ 1/4 →
    (∀ a, ‖diagonalResolvent y a E η-g a‖ ≤ (g a).im/4) →
    2*(16*L^2*s/((n : ℝ)*η))/z.im ≤ 1/2 →
    y ∈ gaussianLinearWardGood s E η L →
    ‖alternatingSchurCoefficient y i S T E η‖ ≤
      (2^(m+1)*(m : ℝ)^(m+1))*Real.sqrt ((n : ℝ)/η)*(4*ϕ)^T.card := by
  intro d g ϕ hSmall₁ hSmall₂ hDiag hAbsorb hGood
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hϕ : 0 ≤ ϕ := Real.sqrt_nonneg _
  have hPoint := norm_alternatingSchurCoefficient_le_of_gaussianLinearWardGood
    u y hs hη hc hL₀ z hz hsz m i S T hS hTcard hTS hiT hT
    hSmall₁ hSmall₂ hDiag hAbsorb hGood
  have hInv : η⁻¹ ≤ Real.sqrt ((n : ℝ)/η)*(4*ϕ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hL₂ : 1 ≤ L^2 := by simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
    calc
      _ = 1/η^2 := by ring
      _ ≤ (4096*L^2/c)/η^2 := div_le_div_of_nonneg_right
        ((le_div_iff₀ hc).2 (by nlinarith only [hc₁,hL₂])) (sq_nonneg _)
      _ = _ := by
        unfold ϕ
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        field_simp [hη.ne',hN.ne',hc.ne']
        ring
  have hr : 0 < T.card := Finset.card_pos.mpr hT
  have hm : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr ((Nat.succ_le_iff.mpr hr).trans hTcard)
  have hMr : (T.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hTcard
  have hEx : T.card+1 ≤ m+1 := Nat.succ_le_succ hTcard
  have hPow₁ : (2 : ℝ)^(T.card+1) ≤ 2^(m+1) :=
    pow_le_pow_right₀ (by norm_num) hEx
  have hPow₂ : (T.card : ℝ)^(T.card+1) ≤ (m : ℝ)^(m+1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hMr _).trans (pow_le_pow_right₀ hm hEx)
  have hCoef := mul_le_mul hPow₁ hPow₂ (by positivity) (by positivity)
  refine hPoint.trans ?_
  calc
    _ = (2^(T.card+1)*(T.card : ℝ)^(T.card+1))*((4*ϕ)^(T.card-1)*η⁻¹) := by ring
    _ ≤ (2^(T.card+1)*(T.card : ℝ)^(T.card+1))*
        ((4*ϕ)^(T.card-1)*(Real.sqrt ((n : ℝ)/η)*(4*ϕ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
    _ = (2^(T.card+1)*(T.card : ℝ)^(T.card+1))*Real.sqrt ((n : ℝ)/η)*(4*ϕ)^T.card := by
      calc
        _ = (2^(T.card+1)*(T.card : ℝ)^(T.card+1))*Real.sqrt ((n : ℝ)/η)*
            ((4*ϕ)^(T.card-1)*(4*ϕ)) := by ring
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity)) (by positivity)

end LevyProbe
