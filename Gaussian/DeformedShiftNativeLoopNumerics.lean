module

public import Gaussian.DeformedShiftNativeMinorLaw

/-! The native contour's lower height absorbs the exceptional
probabilities and makes the minor error small uniformly in height. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- Scalar budgets for simultaneous native trace and Schur-denominator
measured events on the full original variable-width contour. -/
theorem eventually_deformedShift_native_loop_numeric_budgets
    {δ W c b : ℝ} (hδ : 0 < δ) (hW : 0 ≤ W) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ {a L p : ℝ},
      2*(n : ℝ)^(4*δ-1) ≤ a → 0 < L → L ≤ 1 → 0 ≤ p → p ≤ (n : ℝ)^(-32:ℝ) →
      let N := (n : ℝ)
      let K := W*N^δ+2
      1 ≤ N*a ∧ K ≤ N*a ∧ p ≤ (a/N)^16 ∧ p ≤ (a/L)^8 ∧
        K/(N*a)+2/a*p ≤ min (c/2) (b*c/12) := by
  let C := W+2
  let τ := min (c/2) (b*c/12)
  have hC : 0 ≤ C := by unfold C; positivity
  have hτ : 0 < τ := lt_min (half_pos hc) (by positivity)
  have hNinf := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hNinf
  have hErr : Tendsto (fun n : ℕ => C*(n : ℝ)^(-(3*δ))+2*(n : ℝ)^(-1:ℝ)) atTop (𝓝 0) := by
    have h := (((tendsto_rpow_neg_atTop (by positivity : 0 < 3*δ)).comp hNinf).const_mul C).add
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).comp hNinf).const_mul 2)
    simpa only [mul_zero,add_zero,Function.comp_apply] using h
  filter_upwards [eventually_gt_atTop (0:ℕ),hPower.eventually_ge_atTop C,
    hErr.eventually_le_const hτ] with n hn hLarge hSmall
  intro a L p ha hL hL₁ hp₀ hp N K
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  let P := N^δ
  have hP : 1 ≤ P := Real.one_le_rpow hN₁ hδ.le
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hK : K ≤ C*P := by
    unfold K C P
    have h₂ := mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h₂]
  have hPow : N*N^(4*δ-1) = N^(4*δ) := by
    have h := Real.rpow_add hN 1 (4*δ-1)
    rw [Real.rpow_one,show (1:ℝ)+(4*δ-1)=4*δ by ring] at h
    exact h.symm
  have ha₀ : 0 < a := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).trans_le ha
  have hNa : N^(4*δ) ≤ N*a := by
    rw [← hPow]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) (by norm_num : (1:ℝ) ≤ 2)).trans ha
  have hPP : P^4 = N^(4*δ) := by
    unfold P
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have h1 : 1 ≤ N*a := (show 1 ≤ N^(4*δ) by rw [← hPP]; exact one_le_pow₀ hP).trans hNa
  have h2 : K ≤ N*a := by
    refine hK.trans ((mul_le_mul_of_nonneg_right hLarge hP₀.le).trans ?_)
    rw [show P*P = P^2 by ring]
    exact (pow_le_pow_right₀ hP (by decide : (2:ℕ) ≤ 4)).trans (hPP.trans_le hNa)
  have hA : N^(-1:ℝ) ≤ a := by
    rw [Real.rpow_neg hN.le,Real.rpow_one,← one_div]
    exact (div_le_iff₀ hN).2 (by simpa only [mul_comm] using h1)
  have hA₂ : N^(-2:ℝ) ≤ a/N := by
    have he : N^(-1:ℝ)/N = N^(-2:ℝ) := by
      calc
        _ = N^(-1:ℝ)/N^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hN]; norm_num
    exact he.symm.trans_le (div_le_div_of_nonneg_right hA hN.le)
  have hP16 : p ≤ (a/N)^16 := by
    have hEq : (N^(-2:ℝ))^16 = N^(-32:ℝ) := by
      rw [← Real.rpow_mul_natCast hN.le]
      norm_num
    exact hp.trans (hEq.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hA₂ _))
  have hLA : N^(-1:ℝ) ≤ a/L := hA.trans ((le_div_iff₀ hL).2
    (mul_le_of_le_one_right ha₀.le hL₁))
  have hP8 : p ≤ (a/L)^8 := by
    have hEq : (N^(-1:ℝ))^8 = N^(-8:ℝ) := by
      rw [← Real.rpow_mul_natCast hN.le]
      norm_num
    exact hp.trans ((Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (-32:ℝ) ≤ -8)).trans
      (hEq.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hLA _)))
  have hMean₁ : K/(N*a) ≤ C*N^(-(3*δ)) := by
    refine (div_le_div₀ (by positivity : 0 ≤ C*P) hK (Real.rpow_pos_of_pos hN _) hNa).trans_eq ?_
    unfold P
    rw [mul_div_assoc,← Real.rpow_sub hN,show δ-4*δ=-(3*δ) by ring]
  have hMean₂ : 2/a*p ≤ 2*N^(-1:ℝ) := by
    calc
      _ = 2*(p/a) := by ring
      _ ≤ 2*(N^(-32:ℝ)/N^(-1:ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div₀ (Real.rpow_nonneg hN.le (-32)) hp (Real.rpow_pos_of_pos hN _) hA) (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_sub hN]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)) (by norm_num)
  exact ⟨h1,h2,hP16,hP8,(add_le_add hMean₁ hMean₂).trans hSmall⟩

end LevyProbe
