module

public import Gaussian.DysonPaddedTraceTrack

/-! Polynomial reserves for the actual trace mesh under the original padded dimension. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal

namespace LevyProbe

/-- On any originally admissible compact short interval the normalized
left mesh cells stay strictly inside the unit-time padded carrier. -/
theorem dysonPadded_normalized_trace_horizon_room {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1/4) :
    let a := dysonPaddedEnergyScale n
    let M := ((2*n+1:ℕ):ℝ)
    0 ≤ a*T ∧ a*T ≤ 1 ∧ a*T+(M^16)⁻¹ ≤ DysonPaddedPairWindow.normalizedHorizon n 1 := by
  intro a M
  have ha := dysonPaddedEnergyScale_bounds n
  have hM : 2 ≤ M := by
    dsimp [M]
    exact_mod_cast (by omega : 2 ≤ 2*n+1)
  have hA : a*T ≤ 1/4 := (mul_le_of_le_one_left hT ha.2).trans hT₁
  have hInv : (M^16)⁻¹ ≤ (1:ℝ)/4 := by
    have h₀ : (4:ℝ) ≤ M^16 := (by norm_num : (4:ℝ) ≤ (2:ℝ)^16).trans
      (pow_le_pow_left₀ (by norm_num) hM _)
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) h₀
  refine ⟨mul_nonneg (dysonPaddedEnergyScale_pos n).le hT,hA.trans (by norm_num),?_⟩
  have hHor : DysonPaddedPairWindow.normalizedHorizon n 1 = a := by
    rw [DysonPaddedPairWindow.normalizedHorizon_eq,NNReal.coe_one,mul_one]
  rw [hHor]
  exact ((add_le_add hA hInv).trans_eq (by norm_num)).trans ha.1

/-- Extra inverse-polynomial probability power measured on the original
size pays for using the exact enlarged dimension in the conditional mesh. -/
theorem eventually_dysonPadded_probability_budget {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (((n+1:ℕ):ℝ))^(-(D+1)) ≤ (((2*n+1:ℕ):ℝ))^(-D) := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hCast.eventually_ge_atTop ((2:ℝ)^D)] with n hGrow
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hDom : M ≤ 2*N := by dsimp [M,N]; push_cast; linarith
  have hMpow := Real.rpow_le_rpow hM.le hDom hD
  have hDenom : M^D ≤ N^(D+1) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hN.le] at hMpow
    rw [Real.rpow_add hN,Real.rpow_one]
    exact hMpow.trans ((mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hN.le _)).trans_eq (mul_comm _ _))
  change N^(-(D+1)) ≤ M^(-D)
  rw [Real.rpow_neg hN.le,Real.rpow_neg hM.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hM _) hDenom

/-- Every native and ghost coordinate of a capped starting spectrum has
the explicit polynomial bound used to pick its label mesh. -/
theorem abs_dysonPaddedStart_le_outer_add_gap {n : ℕ} (center : Fin (n+1))
    {outer gap : ℝ} (hOuter : 0 ≤ outer) (hGap : 0 ≤ gap)
    {x : Fin (n+1) → ℝ} (hx : ∀ i, |x i| ≤ outer) (j : Fin (2*n+1)) :
    |dysonPaddedStart center outer gap x j| ≤ outer+((2*n+1:ℕ):ℝ)*gap := by
  have hJ₀ : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  have hJ : (j.val:ℝ) ≤ ((2*n+1:ℕ):ℝ) := by exact_mod_cast j.isLt.le
  have hOne : 0 ≤ (((2*n+1:ℕ):ℝ)-(j.val:ℝ))*gap := mul_nonneg (sub_nonneg.2 hJ) hGap
  have hTwo : 0 ≤ (j.val:ℝ)*gap := mul_nonneg hJ₀ hGap
  unfold dysonPaddedStart
  split_ifs with hL hH
  · rw [abs_of_nonpos (by linarith only [hOne,hOuter])]
    calc
      _ = outer+(((2*n+1:ℕ):ℝ)-(j.val:ℝ))*gap := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self _ hJ₀) hGap) outer
  · exact (hx _).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_nonneg (add_nonneg hOuter hTwo)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hJ hGap) outer

end LevyProbe
