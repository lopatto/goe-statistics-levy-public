module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Relative reciprocal perturbation retains the averaged Ward scale. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- A relative perturbation of size at most one half changes the inverse
square by a constant times the same relative error. -/
theorem norm_inv_sq_and_sub_le_of_relative_close
    {x y : ℂ} (hy : y ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hClose : ‖x-y‖ ≤ ε*‖y‖) :
    ‖x⁻¹‖^2 ≤ 4*‖y⁻¹‖^2 ∧
      ‖(x⁻¹)^2-(y⁻¹)^2‖ ≤ 6*ε*‖y⁻¹‖^2 := by
  have hyP : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hLower : ‖y‖/2 ≤ ‖x‖ := by
    have hTri : ‖y‖ ≤ ‖x‖+‖x-y‖ := by
      calc
        _ = ‖x+(y-x)‖ := congrArg norm (by ring)
        _ ≤ _ := by simpa only [norm_sub_rev y x] using norm_add_le x (y-x)
    have hHalf := hClose.trans (mul_le_mul_of_nonneg_right hε' hyP.le)
    linarith only [hTri,hHalf]
  have hxP : 0 < ‖x‖ := (half_pos hyP).trans_le hLower
  have hx : x ≠ 0 := norm_pos_iff.mp hxP
  have hR : ‖x⁻¹‖ ≤ 2*‖y⁻¹‖ := by
    rw [norm_inv,norm_inv,show 2*‖y‖⁻¹ = (‖y‖/2)⁻¹ by field_simp [hyP.ne']]
    exact (inv_le_inv₀ hxP (half_pos hyP)).2 hLower
  constructor
  · exact (pow_le_pow_left₀ (norm_nonneg _) hR 2).trans_eq (by ring)
  have hDiff : ‖x⁻¹-y⁻¹‖ ≤ 2*ε*‖y⁻¹‖ := by
    rw [inv_sub_inv hx hy,norm_div,norm_mul,norm_sub_rev y x,← div_div]
    simp only [div_eq_mul_inv,mul_assoc]
    calc
      _ ≤ (ε*‖y‖)*(2*‖y‖⁻¹*‖y‖⁻¹) := by
        refine mul_le_mul hClose (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hyP.le))
          (by positivity) (by positivity)
        simpa only [norm_inv] using hR
      _ = _ := by rw [norm_inv]; field_simp [hyP.ne']
  have hSum : ‖x⁻¹+y⁻¹‖ ≤ 3*‖y⁻¹‖ :=
    (norm_add_le _ _).trans ((add_le_add hR le_rfl).trans_eq (by ring))
  rw [show (x⁻¹)^2-(y⁻¹)^2 = (x⁻¹-y⁻¹)*(x⁻¹+y⁻¹) by ring,norm_mul]
  exact (mul_le_mul hDiff hSum (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The reciprocal-square sum in LSY v4 (6.75)–(6.76) retains the
reference Ward bound, including the summed relative replacement error. -/
theorem weighted_inv_sq_sum_and_sub_le_of_relative_close
    {ι : Type*} [Fintype ι] {x y : ι → ℂ} (hy : ∀ j, y j ≠ 0)
    {ε w : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (hw : 0 ≤ w)
    (hClose : ∀ j, ‖x j-y j‖ ≤ ε*‖y j‖)
    (hRef : w*(∑ j, ‖(y j)⁻¹‖^2) ≤ 1) :
    w*(∑ j, ‖(x j)⁻¹‖^2) ≤ 4 ∧
      ‖(w : ℂ)*(∑ j, ((x j)⁻¹)^2) - (w : ℂ)*(∑ j, ((y j)⁻¹)^2)‖ ≤ 6*ε := by
  have hp (j : ι) := norm_inv_sq_and_sub_le_of_relative_close (hy j) hε hε' (hClose j)
  constructor
  · calc
      _ ≤ w*(∑ j, 4*‖(y j)⁻¹‖^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hp j).1) hw
      _ = 4*(w*(∑ j, ‖(y j)⁻¹‖^2)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRef (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
  calc
    _ ≤ w*(∑ j, ‖((x j)⁻¹)^2-((y j)⁻¹)^2‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ w*(∑ j, 6*ε*‖(y j)⁻¹‖^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hp j).2) hw
    _ = 6*ε*(w*(∑ j, ‖(y j)⁻¹‖^2)) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRef (by positivity : 0 ≤ 6*ε)

end LevyProbe
