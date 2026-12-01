module

public import Gaussian.MatrixBrownianDyadicLinearity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Dyadic approximations on a translated compact time interval. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace LevyProbe

theorem matrixBrownianShiftedDyadicTime_nested (a T : ℝ≥0)
    {k l : ℕ} (hkl : k ≤ l) {j : ℕ} (hj : j ≤ 2^k) :
    ∃ i ≤ 2^l, matrixBrownianShiftedDyadicTime a T l i =
      matrixBrownianShiftedDyadicTime a T k j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkl
  refine ⟨j*2^d,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul_right _ hj
  · unfold matrixBrownianShiftedDyadicTime
    rw [matrixBrownianDyadicTime_refine T d hj]

theorem matrixBrownianShiftedDyadicTime_mesh (a T : ℝ≥0) {k j : ℕ}
    (hj : j < 2^k) :
    (matrixBrownianShiftedDyadicTime a T k (j+1):ℝ) -
      matrixBrownianShiftedDyadicTime a T k j = (T:ℝ)/(2:ℝ)^k := by
  have h := matrixBrownianDyadicTime_step T hj
  have hle := monotone_matrixBrownianDyadicTime T k (Nat.le_succ j)
  have he := congrArg NNReal.toReal h
  push_cast [NNReal.coe_sub hle] at he
  simpa only [matrixBrownianShiftedDyadicTime,NNReal.coe_add,add_sub_add_left_eq_sub] using he

theorem tendsto_matrixBrownianShiftedDyadicTime_mesh (T : ℝ≥0) :
    Tendsto (fun k : ℕ => (T:ℝ)/(2:ℝ)^k) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  simpa only [inv_pow,← div_eq_mul_inv,mul_zero] using h.const_mul (T:ℝ)

theorem matrixBrownianShiftedDyadicTime_dense (a T : ℝ≥0) {u : ℝ}
    (hu : u ∈ Icc (a:ℝ) ((a:ℝ)+T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k j, j ≤ 2^k ∧ dist (matrixBrownianShiftedDyadicTime a T k j : ℝ) u < δ := by
  have hab : (a:ℝ) ≤ (a:ℝ)+T := le_add_of_nonneg_right T.coe_nonneg
  obtain ⟨v,hv,hd⟩ := (TauCeti.dense_iUnion_range_dyadicPoint hab).exists_dist_lt ⟨u,hu⟩ hδ
  obtain ⟨k,hk⟩ := mem_iUnion.mp hv
  obtain ⟨j,rfl⟩ := hk
  refine ⟨k,j,j.is_le,?_⟩
  have he : (matrixBrownianShiftedDyadicTime a T k j : ℝ) = TauCeti.dyadicPoint hab k j := by
    rw [matrixBrownianShiftedDyadicTime,matrixBrownianDyadicTime_eq_dyadicTime]
    simp only [NNReal.coe_add,TauCeti.coe_dyadicTime,TauCeti.coe_dyadicPoint,add_sub_cancel_left]
  rw [he]
  simpa only [Subtype.dist_eq,dist_comm] using hd

end LevyProbe
