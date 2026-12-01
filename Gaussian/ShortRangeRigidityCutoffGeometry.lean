module

public import Gaussian.ShortRangeWeightedRepulsionSplit

/-! Deterministic cutoff and omitted-edge geometry from classical rigidity. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- A guard inside the classical rigidity band is a witness for every particle farther
to the left, including particles outside the rigidity band. -/
theorem shortRange_cutoff_left_margin_of_rigidity {n : ℕ}
    (x reference : Fin n → ℝ) (hOrder : Monotone x)
    {i j : Fin n} (hij : i ≤ j) {E D : ℝ}
    (hRigid : |x j-reference j| ≤ E) (hRef : reference j ≤ -D-E) :
    x i ≤ -D := by
  have hl := (abs_le.mp hRigid).2
  linarith only [hOrder hij,hl,hRef]

/-- The right-hand guard supplies the corresponding right margin. -/
theorem shortRange_cutoff_right_margin_of_rigidity {n : ℕ}
    (x reference : Fin n → ℝ) (hOrder : Monotone x)
    {i j : Fin n} (hij : j ≤ i) {E D : ℝ}
    (hRigid : |x j-reference j| ≤ E) (hRef : D+E ≤ reference j) :
    D ≤ x i := by
  have hu := (abs_le.mp hRigid).1
  linarith only [hOrder hij,hu,hRef]

/-- On the active rows, all drift neighbors come from the short band. Rigidity and the
lower classical spacing give the quantitative gap required in the logarithmic drift bound. -/
theorem shortRange_far_drift_gap_of_classical_rigidity {n left right localRadius driftRadius
    outerLeft outerRight : ℕ}
    (l r : Fin n) (hl : left ≤ l.val) (hr : r.val ≤ right)
    (hlOuter : outerLeft+driftRadius ≤ l.val) (hrOuter : r.val+driftRadius ≤ outerRight)
    (x reference : Fin n → ℝ) {N C E : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hError : 4*N*C*E ≤ (localRadius:ℝ))
    (hRigid : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x i-reference i| ≤ E)
    (hClass : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference i-reference j|)
    {i : Fin n} (hiL : l ≤ i) (hiR : i ≤ r) :
    ∀ j ∈ shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
      (Nat.dist i.val j.val:ℝ)/(2*C) ≤ N*|x i-x j| := by
  intro j hj
  obtain ⟨hNeighbor,hNotLocal⟩ := Finset.mem_sdiff.mp hj
  have hAdj : shortRangeIndexAdjacent left right driftRadius i j :=
    (Finset.mem_filter.mp hNeighbor).2
  have hiL' : l.val ≤ i.val := hiL
  have hiR' : i.val ≤ r.val := hiR
  have hWithin : Nat.dist i.val j.val ≤ driftRadius := by
    rcases hAdj.2 with hShort | hLeft | hRight
    · exact hShort
    · have := hLeft.1
      omega
    · have := hRight.1
      omega
  have hFar : localRadius < Nat.dist i.val j.val := by
    apply lt_of_not_ge
    intro h
    exact hNotLocal (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAdj.1.symm,h⟩)
  have hi : i.val ∈ Icc outerLeft outerRight := ⟨by omega,by omega⟩
  have hdist₁ := Nat.dist_tri_right i.val j.val
  have hdist₂ := Nat.dist_tri_left' i.val j.val
  have hj' : j.val ∈ Icc outerLeft outerRight := ⟨by omega,by omega⟩
  have hFar' : (localRadius:ℝ) < (Nat.dist i.val j.val:ℝ) := by exact_mod_cast hFar
  have hDiff : |reference i-reference j| ≤ |x i-x j|+2*E := by
    calc
      |reference i-reference j| = |(reference i-x i)+(x i-x j)+(x j-reference j)| := by congr 1; ring
      _ ≤ |reference i-x i|+|x i-x j|+|x j-reference j| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ _ := by
        rw [abs_sub_comm (reference i) (x i)]
        linarith only [hRigid i hi,hRigid j hj']
  have hClass' := (hClass i j hi hj').trans (mul_le_mul_of_nonneg_left hDiff (by positivity))
  apply (div_le_iff₀ (show 0 < 2*C by positivity)).2
  linarith only [hClass',hError,hFar']

end LevyProbe
