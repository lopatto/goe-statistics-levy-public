module

public import Gaussian.WeakDiagonalBudgets

/-! The fixed mask counts used in a high moment fit throughout the native height range. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- Any fixed mask budget and relative-diagonal constant can be absorbed
uniformly down to the native polynomial height floor. -/
theorem eventually_gaussian_mixed_mask_budgets {δ c B : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hc : 0 < c) (hB : 0 ≤ B) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      1 ≤ L ∧ ∀ η, (n : ℝ)^(4*δ-1) ≤ η →
        let ϕ := Real.sqrt (256*L^2/c/((n : ℝ)*η))
        0 < η ∧ 1 ≤ (n : ℝ)*η ∧
        B*L^2/Real.sqrt ((n : ℝ)*η) ≤ 1/4 ∧
        8*(m : ℝ)*ϕ ≤ 1 ∧ 8*(m : ℝ)*ϕ^2 ≤ 1/4 ∧
        2*(16*L^2/c/((n : ℝ)*η)) ≤ 1/2 := by
  let W := 16/Real.sqrt c
  let C := B+4*((m : ℝ)+1)*W
  have hW : 0 < W := div_pos (by norm_num) (Real.sqrt_pos.mpr hc)
  have hC : 0 ≤ C := add_nonneg hB (by positivity)
  filter_upwards [eventually_weakDiagonal_mesh_budgets hδ hδ₄
    (H := 1) (ρ := 1) (A := 1) (b := 1) one_pos one_pos one_pos one_pos hC]
    with n hBudget
  obtain ⟨hFloor,_,hLog,_,_,_,hMain⟩ := hBudget
  refine ⟨hLog,?_⟩
  intro η hη ϕ
  obtain ⟨hNη,hMain,_⟩ := hMain η hη
  let L := Real.log n
  have hEta : 0 < η := hFloor.trans_le hη
  have hL : 0 ≤ L := zero_le_one.trans hLog
  have hL₂ : L ≤ L^2 := by
    have h := mul_nonneg hL (sub_nonneg.mpr hLog)
    nlinarith only [h]
  have hX : 0 ≤ L^2/Real.sqrt ((n : ℝ)*η) := by positivity
  have hMain' : C*(L^2/Real.sqrt ((n : ℝ)*η)) ≤ 1/4 := by
    simpa only [mul_div_assoc] using hMain
  have hBound : B*L^2/Real.sqrt ((n : ℝ)*η) ≤ 1/4 := by
    rw [mul_div_assoc]
    have hBC : B ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_right hBC hX).trans hMain'
  have hPhiEq : ϕ = W*(L/Real.sqrt ((n : ℝ)*η)) := by
    change Real.sqrt (256*L^2/c/((n : ℝ)*η)) = _
    rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 256),Real.sqrt_sq hL,
      show Real.sqrt 256 = 16 by
        rw [show (256 : ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    unfold W
    ring
  have hPhi : ϕ ≤ W*(L^2/Real.sqrt ((n : ℝ)*η)) := by
    rw [hPhiEq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL₂ (by positivity)) hW.le
  have hφ : 0 ≤ ϕ := Real.sqrt_nonneg _
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hDose : 4*((m : ℝ)+1)*ϕ ≤ 1/4 := by
    calc
      _ ≤ 4*((m : ℝ)+1)*(W*(L^2/Real.sqrt ((n : ℝ)*η))) :=
        mul_le_mul_of_nonneg_left hPhi (by positivity)
      _ = (4*((m : ℝ)+1)*W)*(L^2/Real.sqrt ((n : ℝ)*η)) := by ring
      _ ≤ C*(L^2/Real.sqrt ((n : ℝ)*η)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hX
      _ ≤ _ := hMain'
  have hSmall : ϕ ≤ 1/16 := by nlinarith only [hDose,mul_nonneg hm hφ]
  have hSmall₁ : 8*(m : ℝ)*ϕ ≤ 1/2 := by nlinarith only [hDose,hφ]
  have hSmall₂ : 8*(m : ℝ)*ϕ^2 ≤ 1/4 := by
    calc
      _ = (8*(m : ℝ)*ϕ)*ϕ := by ring
      _ ≤ (1/2)*(1/2) := mul_le_mul hSmall₁ (hSmall.trans (by norm_num)) hφ (by norm_num)
      _ = _ := by norm_num
  have hAbs : 2*(16*L^2/c/((n : ℝ)*η)) = ϕ^2/8 := by
    change _ = (Real.sqrt (256*L^2/c/((n : ℝ)*η)))^2/8
    rw [Real.sq_sqrt (by positivity)]
    ring
  refine ⟨hEta,hNη,hBound,hSmall₁.trans (by norm_num),hSmall₂,?_⟩
  rw [hAbs]
  nlinarith only [pow_le_pow_left₀ hφ (hSmall.trans (by norm_num : (1/16 : ℝ) ≤ 1)) 2]

end LevyProbe
