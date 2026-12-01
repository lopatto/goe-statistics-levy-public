module

public import Gaussian.TruncatedCauchyTimeProfile
public import Gaussian.TruncatedCauchySmoothingCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative space and time variation on a strictly positive cutoff clock.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- The space- and time-Lipschitz bounds for the cutoff density have
the same positive-time inverse square. This is the clock replacement
in (3.162) and (3.196). -/
theorem abs_sub_truncatedCauchyLebesgueDensity_le_space_time
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {floor s t : ℝ} (hFloor : 0 < floor) (hs : floor ≤ s) (ht : floor ≤ t)
    (hClock : (density : ℝ) * max s t ≤ (cutoff : ℝ)) (x y : ℝ) :
    let γ := Real.pi * (density : ℝ) * floor
    let spaceConstant := 6 * Real.exp (2 * (Real.pi + 1)) / (Real.pi * γ^2)
    let timeConstant := ((density : ℝ) / Real.pi) *
      (36 * Real.exp (2 * (Real.pi + 1)) + (8 * Real.pi + 2) * Real.exp 2) / γ^2
    |truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff x -
      truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff y| ≤
      spaceConstant * |x - y| + timeConstant * |s - t| := by
  intro γ spaceConstant timeConstant
  have hγ : 0 < γ := by unfold γ; positivity
  have hDensity₀ : 0 < (density : ℝ) := hDensity
  have hCutoff₀ : 0 < (cutoff : ℝ) := hCutoff
  have hWindow (v : ℝ) (hv : v ∈ uIcc s t) : floor ≤ v ∧ (density : ℝ) * v ≤ (cutoff : ℝ) :=
    ⟨(le_min hs ht).trans hv.1,(mul_le_mul_of_nonneg_left hv.2 hDensity₀.le).trans hClock⟩
  have hExp (v : ℝ) (hv : (density : ℝ) * v ≤ (cutoff : ℝ)) :
      let u := 2 * v * (density : ℝ) / (cutoff : ℝ)
      Real.exp u ≤ Real.exp 2 ∧ Real.exp (u * (Real.pi + 1)) ≤ Real.exp (2 * (Real.pi + 1)) := by
    intro u
    have hu : u ≤ 2 := (div_le_iff₀ hCutoff₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)])
    exact ⟨Real.exp_le_exp.mpr hu,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (by positivity))⟩
  let q (v : ℝ) (z : ℝ) := truncatedCauchyLebesgueDensity (Real.toNNReal v) density cutoff z
  have hS : |q s x - q s y| ≤ spaceConstant * |x - y| := by
    have hlo : 0 < s := hFloor.trans_le hs
    have hTime : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hlo
    let β := Real.pi * (density : ℝ) * s
    let u := 2 * s * (density : ℝ) / (cutoff : ℝ)
    have hβ : γ ≤ β := mul_le_mul_of_nonneg_left hs (by positivity)
    have h := abs_sub_truncatedCauchyLebesgueDensity_le_min hTime hDensity hCutoff x y
    dsimp only at h
    rw [Real.coe_toNNReal _ hlo.le] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_)
    calc
      _ = (6 * Real.exp (u * (Real.pi + 1)) / (Real.pi * β^2)) * |x - y| := by
        change 2 * (3 * Real.exp (u * (Real.pi + 1)) * (Real.pi⁻¹ * β⁻¹)) * (|x - y| / β) = _
        simp only [div_eq_mul_inv,mul_inv]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hExp s (hWindow s left_mem_uIcc).2).2 (by norm_num))
        · exact mul_pos Real.pi_pos (sq_pos_of_pos hγ)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hβ 2) Real.pi_pos.le
  have hDeriv (v : ℝ) (hv : v ∈ uIcc s t) : |deriv (fun w => q w y) v| ≤ timeConstant := by
    have hV := hWindow v hv
    have hPos : 0 < v := hFloor.trans_le hV.1
    let β := Real.pi * (density : ℝ) * v
    let u := 2 * v * (density : ℝ) / (cutoff : ℝ)
    have hβ : γ ≤ β := mul_le_mul_of_nonneg_left hV.1 (by positivity)
    have hβpos := hγ.trans_le hβ
    have hDenom : γ^2 ≤ y^2 + β^2 := (pow_le_pow_left₀ hγ.le hβ 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    have h := abs_deriv_time_truncatedCauchyLebesgueDensity_le (Real.toNNReal_pos.mpr hPos) hDensity hCutoff y
    dsimp only at h
    rw [Real.coe_toNNReal _ hPos.le,Real.coe_toNNReal _ hβpos.le] at h
    refine h.trans ?_
    apply div_le_div₀ (by positivity) _ (sq_pos_of_pos hγ) hDenom
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hExp v hV.2).2 (by norm_num))
      (mul_le_mul_of_nonneg_left (hExp v hV.2).1 (by positivity))) (by positivity)
  have hDiff (v : ℝ) (hv : v ∈ uIcc s t) : DifferentiableAt ℝ (fun w => q w y) v :=
    (hasDerivAt_truncatedCauchyLebesgueDensity (hFloor.trans_le (hWindow v hv).1) hDensity hCutoff y).differentiableAt
  have hT : |q s y - q t y| ≤ timeConstant * |s - t| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hDiff
      (fun v hv => by simpa only [Real.norm_eq_abs] using hDeriv v hv) (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
    simpa only [Real.norm_eq_abs] using h
  exact (abs_sub_le (q s x) (q s y) (q t y)).trans (add_le_add hS hT)

end LevyProbe
