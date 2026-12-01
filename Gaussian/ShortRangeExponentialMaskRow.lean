module

public import Gaussian.ShortRangeExponentialWeight
public import Gaussian.ShortRangeWeightBounds
public import Gaussian.ShortRangeCutoffAdjacency
public import Gaussian.ShortRangeAnnularIndices

/-! The spatial plateau removes every long same-side edge from the weighted rate error. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- A long same-side edge on a constant cutoff plateau contributes zero. On the remaining
band, the reciprocal-square factor is canceled by the squared exponential weight difference. -/
theorem shortRange_index_exponentialWeightRow_le {n : ℕ} (left right radius : ℕ)
    (x : Fin n → ℝ) (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ) (hψ₁ : ∀ y, |deriv ψ y| ≤ 1)
    {N ν D : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hSmall : ν*D/2 ≤ 1)
    (hPlate : ∀ i j, shortRangeIndexAdjacent left right radius i j → radius < Nat.dist i.val j.val →
      ψ (x i) = ψ (x j))
    (hGap : ∀ i j, Nat.dist i.val j.val ≤ radius → ψ (x i) ≠ ψ (x j) → |x i-x j| ≤ D)
    (i : Fin n) :
    let w (j : Fin n) := Real.exp (ν*ψ (x j)/2)
    (∑ j, shortRangeIndexRate left right radius N⁻¹ x i j * (w j-w i)^2/(w i*w j)) ≤
      (2*(radius:ℝ))*(Real.exp 1*ν^2/N) := by
  classical
  intro w
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ Nat.dist i.val j.val ≤ radius ∧ ψ (x i) ≠ ψ (x j))
  have hS (j : Fin n) : j ∈ S ↔ j ≠ i ∧ Nat.dist i.val j.val ≤ radius ∧ ψ (x i) ≠ ψ (x j) := by simp [S]
  have hCard : S.card ≤ 2*radius := (Finset.card_le_card (show S ⊆
      Finset.univ.filter (fun j => j ≠ i ∧ Nat.dist i.val j.val ≤ radius) from by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hS j).mp hj |>.1, (hS j).mp hj |>.2.1⟩)).trans
      (card_shortRange_neighbors_le i radius)
  have hLip (j : Fin n) (_ : j ∈ S) : |ψ (x j)-ψ (x i)| ≤ |x j-x i| := by
    simpa only [one_mul] using abs_shortRange_weight_sub_le hψ hψ₁ (x j) (x i)
  have hExpSmall (j : Fin n) (hj : j ∈ S) : |ν*(ψ (x j)-ψ (x i))/2| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_mul,abs_of_nonneg hν]
    apply le_trans _ hSmall
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left ((hLip j hj).trans _) hν
    rw [abs_sub_comm]
    exact hGap i j ((hS j).mp hj).2.1 ((hS j).mp hj).2.2
  let V (j : Fin n) := (N*(x j-x i)^2)⁻¹*((w j-w i)^2/(w i*w j))
  have hTerm (j : Fin n) : shortRangeIndexRate left right radius N⁻¹ x i j *(w j-w i)^2/(w i*w j) =
      if j ∈ S then V j else 0 := by
    by_cases hj : j ∈ S
    · have h := (hS j).mp hj
      have hEdge : shortRangeIndexAdjacent left right radius i j := ⟨h.1.symm, Or.inl h.2.1⟩
      rw [ite_eq_left hj,shortRangeIndexRate,ite_eq_left hEdge]
      dsimp only [V]
      rw [show (x j-x i)^2 = (x i-x j)^2 by ring,mul_inv_rev]
      ring
    · rw [ite_eq_right hj]
      by_cases he : shortRangeIndexAdjacent left right radius i j
      · have hEq : ψ (x i) = ψ (x j) := by
          by_cases hdist : Nat.dist i.val j.val ≤ radius
          · exact not_ne_iff.mp (fun h => hj ((hS j).mpr ⟨he.1.symm,hdist,h⟩))
          · exact hPlate i j he (lt_of_not_ge hdist)
        have hw : w j = w i := by simp only [w,hEq]
        rw [hw, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
      · simp [shortRangeIndexRate,he]
  simp_rw [hTerm,← Finset.sum_filter]
  have hFilt : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
  rw [hFilt]
  exact (shortRange_exponentialWeightRow_le S i x (ψ ∘ x) ν hN hLip hExpSmall).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity))

end LevyProbe
