module

public import Gaussian.DysonClusterQuadratic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic drift identities for a finite cluster radius. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

theorem abs_sum_dysonClusterCenteredForce_le (x r : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, |r i| ≤ M) :
    |∑ i, (x i-dysonClusterCenter x)*r i| ≤
      Real.sqrt (dysonClusterRadiusSq x)*(Real.sqrt (Fintype.card ι:ℝ)*M) := by
  have hR := dysonClusterRadiusSq_nonneg x
  have hS : (∑ i, (r i)^2) ≤ (Fintype.card ι:ℝ)*M^2 := by
    calc
      _ ≤ ∑ _ : ι, M^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound i) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => x i-dysonClusterCenter x) r
  have hSq : |∑ i, (x i-dysonClusterCenter x)*r i|^2 ≤
      (Real.sqrt (dysonClusterRadiusSq x)*(Real.sqrt (Fintype.card ι:ℝ)*M))^2 := by
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hR,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hC.trans (mul_le_mul_of_nonneg_left hS hR)
  apply le_of_not_gt
  intro h
  exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0))

/-- The internal reciprocal interactions contribute exactly the number of
ordered included edges, scaled by the inverse matrix size. -/
theorem dysonCluster_centered_drift_eq (x force : ι → ℝ) (c : ι → ι → ℝ)
    (N : ℝ) (hSym : ∀ i j, c j i = c i j) (hGap : ∀ i j, c i j ≠ 0 → x i ≠ x j) :
    2 * (∑ i, (x i-dysonClusterCenter x) *
      (N⁻¹*(∑ j, c i j/(x i-x j)) + force i)) =
      N⁻¹*(∑ i, ∑ j, c i j) + 2*(∑ i, (x i-dysonClusterCenter x)*force i) := by
  have hTerm (i : ι) :
      (x i-dysonClusterCenter x)*(N⁻¹*(∑ j, c i j/(x i-x j))+force i) =
        N⁻¹*((x i-dysonClusterCenter x)*∑ j, c i j/(x i-x j)) +
          (x i-dysonClusterCenter x)*force i := by ring
  simp only [hTerm,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [sum_mul_clusterRepulsion_eq_half_edges c x (dysonClusterCenter x) hSym hGap]
  ring

end LevyProbe
