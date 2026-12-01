module

public import Gaussian.ShortRangeCutoffBand
public import Gaussian.ShortRangeFarRepulsion
public import Gaussian.ShortRangeCappedPrefixEquation

/-! The local reciprocal drift fits the shorter energy mask and the remaining active drift is bounded. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- Pure index-band interactions, excluding the diagonal and all exterior additions. -/
def shortRangeLocalBand {n : ℕ} (radius : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ Nat.dist i.val j.val ≤ radius

theorem shortRangeLocalBand_subset {n left right r R : ℕ} (hR : r ≤ R) (i : Fin n) :
    shortRangeLocalBand r i ⊆ shortRangeIndexNeighbors left right R i := by
  intro j hj
  obtain ⟨hne,hD⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,Or.inl (hD.trans hR)⟩

/-- The local mask has symmetric coefficients with row sum at most twice the radius,
and its reciprocal-square rates are bounded by the longer finite-speed mask rates. -/
theorem shortRange_localBand_ito_data {n : ℕ} (left right r R : ℕ) (hR : r ≤ R)
    (x : Fin n → ℝ) {N : ℝ} (hN : 0 < N) :
    let c (i j : Fin n) : ℝ := if j ∈ shortRangeLocalBand r i then 1 else 0
    (∀ i j, c j i = c i j) ∧ (∀ i j, 0 ≤ c i j) ∧ (∀ i, ∑ j, c i j ≤ 2*(r:ℝ)) ∧
      ∀ i j, c i j/(N*(x i-x j)^2) ≤ shortRangeIndexRate left right R N⁻¹ x i j := by
  classical
  intro c
  have hM (i j : Fin n) : j ∈ shortRangeLocalBand r i ↔ i ∈ shortRangeLocalBand r j := by
    simp only [shortRangeLocalBand,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist_comm i.val j.val,ne_comm]
  refine ⟨fun i j => by simp only [c,hM i j],fun i j => by unfold c; split <;> norm_num,?_,?_⟩
  · intro i
    have hE : ∑ j : Fin n, c i j = (shortRangeLocalBand r i).card := by
      unfold c
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun j => j ∈ shortRangeLocalBand r i) = shortRangeLocalBand r i := by
        ext j
        simp
      rw [he]
      simp
    rw [hE]
    exact_mod_cast card_shortRange_neighbors_le i r
  · intro i j
    by_cases h : j ∈ shortRangeLocalBand r i
    · have hJ : shortRangeIndexAdjacent left right R i j :=
        (Finset.mem_filter.mp (shortRangeLocalBand_subset hR i h)).2
      simp only [c,h,ite_true,shortRangeIndexRate,hJ,one_div,mul_inv_rev]
      rw [mul_comm]
    · simp only [c,h,ite_false,zero_div]
      exact shortRangeIndexRate_nonneg left right R (inv_nonneg.mpr hN.le) x i j

/-- The distant portion of the actual shortened path drift contributes only a logarithmic
weighted loss. A cutoff derivative that is zero outside the controlled rows removes those rows. -/
theorem shortRange_recentered_drift_split {n : ℕ} (left right r R : ℕ) (hR : r ≤ R)
    (x F : Fin n → ℝ) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : ∀ y, |deriv ψ y| ≤ 1)
    {N A H : ℝ} (hN : 0 < N) (hA : 0 < A) (hH : 0 ≤ H)
    (hBounds : ∀ i : Fin n, deriv ψ (x i) ≠ 0 →
      |F i-θ| ≤ H ∧ ∀ j ∈ shortRangeIndexNeighbors left right R i \ shortRangeLocalBand r i,
        (Nat.dist i.val j.val:ℝ)/A ≤ N*|x i-x j|) :
    let c (i j : Fin n) : ℝ := if j ∈ shortRangeLocalBand r i then 1 else 0
    let b (i : Fin n) := (∑ j ∈ shortRangeIndexNeighbors left right R i \ shortRangeLocalBand r i,
      (N*(x i-x j))⁻¹)+F i-θ
    (∀ i, shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right R) N x i+F i-θ =
      (∑ j, c i j/(N*(x i-x j)))+b i) ∧
    ∀ i, |deriv ψ (x i)*b i| ≤ 2*A*(1+Real.log (n:ℝ))+H := by
  classical
  intro c b
  have hSplit (i : Fin n) : (∑ j, c i j/(N*(x i-x j))) =
      ∑ j ∈ shortRangeLocalBand r i, (N*(x i-x j))⁻¹ := by
    have he (j : Fin n) : c i j/(N*(x i-x j)) =
        if j ∈ shortRangeLocalBand r i then (N*(x i-x j))⁻¹ else 0 := by
      by_cases hj : j ∈ shortRangeLocalBand r i <;> simp [c,hj,one_div]
    simp_rw [he,← Finset.sum_filter]
    have he' : Finset.univ.filter (fun j => j ∈ shortRangeLocalBand r i) = shortRangeLocalBand r i := by ext j; simp
    rw [he']
  constructor
  · intro i
    rw [hSplit]
    unfold shortRangeMaskedDysonRepulsion
    have hEq : N⁻¹*(∑ j ∈ shortRangeIndexNeighbors left right R i, (x i-x j)⁻¹) =
        ∑ j ∈ shortRangeIndexNeighbors left right R i, (N*(x i-x j))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [mul_inv_rev,mul_comm])
    rw [hEq,← Finset.sum_sdiff (shortRangeLocalBand_subset hR i)]
    unfold b
    ring
  · intro i
    have hN' : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hN'
    by_cases hi : deriv ψ (x i) = 0
    · simp only [hi,zero_mul,abs_zero]
      positivity
    · obtain ⟨hF,hGap⟩ := hBounds i hi
      have hAbs := abs_shortRange_farRepulsion_le i
        (shortRangeIndexNeighbors left right R i \ shortRangeLocalBand r i) x hN hA
        (fun j hj _ => by
          have he : (j.val-i.val)+(i.val-j.val) = Nat.dist i.val j.val := by unfold Nat.dist; omega
          rw [he]
          exact hGap j hj)
      have hB : |b i| ≤ 2*A*(1+Real.log (n:ℝ))+H := by
        unfold b
        rw [add_sub_assoc]
        exact (abs_add_le ..).trans (add_le_add hAbs hF)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hψ (x i)) (abs_nonneg _)).trans (by rw [one_mul]; exact hB)

end LevyProbe
