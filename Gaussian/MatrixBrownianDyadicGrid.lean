module

public import TauCeti.Topology.Instances.Real.DyadicGrid
import Mathlib.Analysis.SpecificLimits.Basic

/-! Natural-index versions of deterministic dyadic grids, including arbitrary-level refinements. -/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace LevyProbe

/-- The dyadic grid on `[0,T]`, held at its terminal value after the final index. -/
def matrixBrownianDyadicTime (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2^k) : ℕ) : ℝ≥0) * (T / (2:ℝ≥0)^k)

theorem matrixBrownianDyadicTime_eq_of_le (T : ℝ≥0) {k j : ℕ} (hj : j ≤ 2^k) :
    matrixBrownianDyadicTime T k j = (j : ℝ≥0) * (T / (2:ℝ≥0)^k) := by
  rw [matrixBrownianDyadicTime, min_eq_left hj]

/-- The grid agrees with the finite-indexed dyadic Brownian grid in Tau Ceti. -/
theorem matrixBrownianDyadicTime_eq_dyadicTime (T : ℝ≥0) (k : ℕ) (j : Fin (2^k+1)) :
    matrixBrownianDyadicTime T k j = TauCeti.dyadicTime T k j := by
  rw [matrixBrownianDyadicTime_eq_of_le T (Nat.le_of_lt_succ j.isLt), TauCeti.dyadicTime_def]

theorem monotone_matrixBrownianDyadicTime (T : ℝ≥0) (k : ℕ) :
    Monotone (matrixBrownianDyadicTime T k) := by
  intro i j hij
  unfold matrixBrownianDyadicTime
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_min hij (le_refl (2^k : ℕ))) (by positivity)

@[simp] theorem matrixBrownianDyadicTime_zero (T : ℝ≥0) (k : ℕ) :
    matrixBrownianDyadicTime T k 0 = 0 := by simp [matrixBrownianDyadicTime]

@[simp] theorem matrixBrownianDyadicTime_last (T : ℝ≥0) (k : ℕ) :
    matrixBrownianDyadicTime T k (2^k) = T := by
  rw [matrixBrownianDyadicTime_eq_of_le T le_rfl, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel₀ _ (by positivity)

/-- Each dyadic step before the terminal index has the exact constant width. -/
theorem matrixBrownianDyadicTime_step (T : ℝ≥0) {k j : ℕ} (hj : j < 2^k) :
    matrixBrownianDyadicTime T k (j+1) - matrixBrownianDyadicTime T k j = T / (2:ℝ≥0)^k := by
  rw [matrixBrownianDyadicTime_eq_of_le T (Nat.succ_le_of_lt hj), matrixBrownianDyadicTime_eq_of_le T hj.le]
  simp only [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_left]

/-- A coarse dyadic time is exactly the fine time at the corresponding multiplied index. -/
theorem matrixBrownianDyadicTime_refine (T : ℝ≥0) (d : ℕ) {k j : ℕ} (hj : j ≤ 2^k) :
    matrixBrownianDyadicTime T (k+d) (j*2^d) = matrixBrownianDyadicTime T k j := by
  have hj' : j*2^d ≤ (2:ℕ)^(k+d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hj
  rw [matrixBrownianDyadicTime_eq_of_le T hj', matrixBrownianDyadicTime_eq_of_le T hj]
  apply NNReal.eq
  push_cast
  rw [pow_add]
  field_simp [show (2:ℝ)^d ≠ 0 by positivity, show (2:ℝ)^k ≠ 0 by positivity]

/-- The mesh width of the natural-index dyadic grids tends to zero. -/
theorem eventually_matrixBrownianDyadicTime_mesh_le (T δ : ℝ≥0) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ j < (2:ℕ)^k,
      matrixBrownianDyadicTime T k (j+1) - matrixBrownianDyadicTime T k j ≤ δ := by
  have hPow := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ≥0)⁻¹) (by norm_num)
  have hLim : Tendsto (fun k => T / (2:ℝ≥0)^k) atTop (𝓝 0) := by
    simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using hPow.const_mul T
  filter_upwards [hLim.eventually_lt_const hδ] with k hk
  intro j hj
  rw [matrixBrownianDyadicTime_step T hj]
  exact hk.le

end LevyProbe
