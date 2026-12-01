module

public import Gaussian.DysonRankPadding
public import Mathlib.Data.Finset.Sort

/-! The two disjoint rank blocks and their exact geometry in Appendix C.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The original ranks occupy exactly one consecutive subset of the padded array. -/
def dysonPaddedNativeRanks {n : ℕ} (center : Fin (n+1)) : Finset (Fin (2*n+1)) :=
  Finset.univ.map (dysonPaddedRank center).toEmbedding

@[simp] theorem mem_dysonPaddedNativeRanks {n : ℕ} (center : Fin (n+1)) (j : Fin (2*n+1)) :
    j ∈ dysonPaddedNativeRanks center ↔ j ∈ range (dysonPaddedRank center) := by
  simp [dysonPaddedNativeRanks,Set.mem_range]

@[simp] theorem card_dysonPaddedNativeRanks {n : ℕ} (center : Fin (n+1)) :
    (dysonPaddedNativeRanks center).card = n+1 := by
  simp [dysonPaddedNativeRanks]

/-- Enumerate the `N−1` padding ranks in their inherited strict order. -/
def dysonPaddedGhostRank {n : ℕ} (center : Fin (n+1)) : Fin n ↪o Fin (2*n+1) :=
  (dysonPaddedNativeRanks center)ᶜ.orderEmbOfFin (by simp [Finset.card_compl]; omega)

@[simp] theorem range_dysonPaddedGhostRank {n : ℕ} (center : Fin (n+1)) :
    range (dysonPaddedGhostRank center) = (dysonPaddedNativeRanks center : Set (Fin (2*n+1)))ᶜ := by
  simp [dysonPaddedGhostRank,Finset.range_orderEmbOfFin,Finset.coe_compl]

theorem dysonPaddedGhostRank_side {n : ℕ} (center : Fin (n+1)) (j : Fin (2*n+1))
    (hGhost : j ∉ dysonPaddedNativeRanks center) :
    j.val < n-center.val ∨ n-center.val+(n+1) ≤ j.val := by
  have h := mt ((mem_dysonPaddedNativeRanks center j).2) hGhost
  rw [mem_range_dysonPaddedRank_iff] at h
  omega

/-- Every initial ghost-to-ghost gap has at least the prescribed arithmetic
separation, including a jump from one exterior component to the other. -/
theorem sub_dysonPaddedStart_ge_of_ghosts {n : ℕ} (center : Fin (n+1))
    {outer gap : ℝ} (hGap : 0 ≤ gap) (hOuter : gap ≤ 2*outer)
    (x : Fin (n+1) → ℝ) {i j : Fin (2*n+1)} (hij : i < j)
    (hi : i ∉ dysonPaddedNativeRanks center) (hj : j ∉ dysonPaddedNativeRanks center) :
    gap ≤ dysonPaddedStart center outer gap x j-dysonPaddedStart center outer gap x i := by
  have hRank : i.val < j.val := hij
  have hStep : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hRank
  have hMul : gap ≤ ((j.val:ℝ)-(i.val:ℝ))*gap := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ (j.val:ℝ)-(i.val:ℝ) by linarith only [hStep]) hGap
    simpa only [one_mul] using h
  rcases dysonPaddedGhostRank_side center i hi with hI | hI
  · rcases dysonPaddedGhostRank_side center j hj with hJ | hJ
    · unfold dysonPaddedStart
      rw [ite_eq_left hI,ite_eq_left hJ]
      linarith only [hMul]
    · have hleft := dysonPaddedStart_left_le center outer hGap x hI
      have hright := le_dysonPaddedStart_right center outer hGap x hJ
      linarith only [hleft,hright,hOuter]
  · rcases dysonPaddedGhostRank_side center j hj with hJ | hJ
    · omega
    · unfold dysonPaddedStart
      rw [ite_eq_right (show ¬j.val < n-center.val by omega),dite_eq_right (not_lt.mpr hJ),
        ite_eq_right (show ¬i.val < n-center.val by omega),dite_eq_right (not_lt.mpr hI)]
      linarith only [hMul]

/-- Uniform displacement of the ghosts and a native position bound give an
explicit cross-block gap in the decoupled padded array. -/
theorem abs_sub_ge_of_dysonPadded_ghost {n : ℕ} (center : Fin (n+1)) (outer : ℝ)
    {gap : ℝ} (hGap : 0 ≤ gap) (start : Fin (n+1) → ℝ)
    (z : Fin (2*n+1) → ℝ) {rough deviation : ℝ} {i j : Fin (2*n+1)}
    (hi : i ∈ dysonPaddedNativeRanks center) (hj : j ∉ dysonPaddedNativeRanks center)
    (hNative : |z i| ≤ rough) (hGhost : |z j-dysonPaddedStart center outer gap start j| ≤ deviation) :
    outer-(rough+deviation) ≤ |z i-z j| := by
  rw [abs_le] at hNative hGhost
  rcases dysonPaddedGhostRank_side center j hj with hJ | hJ
  · have hStart := dysonPaddedStart_left_le center outer hGap start hJ
    exact (show outer-(rough+deviation) ≤ z i-z j from by linarith only [hStart,hNative.1,hGhost.2])
      |>.trans (le_abs_self _)
  · have hStart := le_dysonPaddedStart_right center outer hGap start hJ
    exact (show outer-(rough+deviation) ≤ -(z i-z j) from by linarith only [hStart,hNative.2,hGhost.1])
      |>.trans (neg_le_abs _)

end LevyProbe
