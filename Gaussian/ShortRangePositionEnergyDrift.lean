module

public import Gaussian.DysonClusterRepulsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reciprocal interactions contribute a bounded drift to the total positioning energy. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- Up to the gap cap, reciprocal singularities cancel exactly in the L²
position drift. Bounded external forcing leaves a coefficient that does not
depend on the size of the smallest gap or on a position cap. -/
theorem shortRange_positionEnergy_drift_le {ι : Type*} [Fintype ι]
    (x force : ι → ℝ) (c : ι → ι → ℝ) {N M : ℝ} (hN : 0 < N) (_hM : 0 ≤ M)
    (σ : ℝ) (hSym : ∀ i j, c j i = c i j)
    (hGap : ∀ i j, c i j ≠ 0 → x i ≠ x j) (hMask : ∀ i j, c i j ≤ 1)
    (hForce : ∀ i, |force i| ≤ M) :
    (∑ i, (2*x i*(N⁻¹*(∑ j, c i j/(x i-x j))+force i) + σ^2)) ≤
      (1+M^2+σ^2+(Fintype.card ι:ℝ)/N)*(∑ i, (1+(x i)^2)) := by
  let n : ℝ := Fintype.card ι
  let R : ℝ := ∑ i, (x i)^2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hPair : (∑ i, ∑ j, c i j) ≤ n^2 := by
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hMask i j
      _ = n^2 := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,n,pow_two]
  have hFor (i : ι) : 2*x i*force i ≤ (x i)^2+M^2 := by
    have hSq : (force i)^2 ≤ M^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hForce i) 2
    nlinarith only [hSq,sq_nonneg (x i-force i)]
  have hForSum : (∑ i, 2*x i*force i) ≤ R+n*M^2 := by
    calc
      _ ≤ ∑ i, ((x i)^2+M^2) := Finset.sum_le_sum fun i _ => hFor i
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,R,n]
  have hTerm (i : ι) :
      2*x i*(N⁻¹*(∑ j, c i j/(x i-x j))+force i) =
        2*N⁻¹*(x i*∑ j, c i j/(x i-x j)) + 2*x i*force i := by ring
  have hInt := sum_mul_clusterRepulsion_eq_half_edges c x 0 hSym hGap
  simp only [sub_zero] at hInt
  simp only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hInt]
  change 2*N⁻¹*((∑ i, ∑ j, c i j)/2) + (∑ i, 2*x i*force i)+n*σ^2 ≤
    (1+M^2+σ^2+n/N)*(n+R)
  have hP : N⁻¹*(∑ i, ∑ j, c i j) ≤ N⁻¹*n^2 :=
    mul_le_mul_of_nonneg_left hPair (inv_nonneg.mpr hN.le)
  have hK : 0 ≤ M^2+σ^2+n/N := by positivity
  calc
    _ ≤ N⁻¹*n^2+(R+n*M^2)+n*σ^2 := by
      have hEq : 2*N⁻¹*((∑ i, ∑ j, c i j)/2) = N⁻¹*(∑ i, ∑ j, c i j) := by ring
      rw [hEq]
      exact add_le_add (add_le_add hP hForSum) le_rfl
    _ ≤ _ := by
      rw [div_eq_mul_inv] at hK ⊢
      nlinarith only [hn,mul_nonneg hK hR]

end LevyProbe
