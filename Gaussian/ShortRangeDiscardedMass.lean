module

public import Gaussian.ShortRangeRigidityRates
public import Gaussian.ShortRangeRigidityCorridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform generator norms for the interactions omitted by shortening the cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {n : ℕ}

/-- The omitted rates retain symmetry because both cutoff masks are symmetric. -/
theorem shortRangeIndexDiscardedRate_comm (left right small large : ℕ) (scale : ℝ)
    (z : Fin n → ℝ) (i j : Fin n) :
    shortRangeIndexDiscardedRate left right small large scale z i j =
      shortRangeIndexDiscardedRate left right small large scale z j i := by
  have h : (shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j) ↔
      (shortRangeIndexAdjacent left right large j i ∧ ¬shortRangeIndexAdjacent left right small j i) :=
    and_congr (shortRangeIndexAdjacent_comm left right large i j)
      (not_congr (shortRangeIndexAdjacent_comm left right small i j))
  by_cases hij : shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j
  · simp only [shortRangeIndexDiscardedRate, ite_eq_left hij, ite_eq_left (h.mp hij), sub_sq_comm]
  · simp only [shortRangeIndexDiscardedRate, ite_eq_right hij, ite_eq_right (fun h' => hij (h.mpr h'))]

/-- Every omitted edge is in the region of rigidity when that region
extends past the two cutoff boundaries by the larger jump radius. -/
theorem shortRangeIndexDiscardedRate_endpoints_mem {left right small large outerLeft outerRight : ℕ}
    {scale : ℝ} {z : Fin n → ℝ} {i j : Fin n}
    (hLeft : outerLeft + large ≤ left) (hRight : right + large ≤ outerRight)
    (h : shortRangeIndexDiscardedRate left right small large scale z i j ≠ 0) :
    i.val ∈ Icc outerLeft outerRight ∧ j.val ∈ Icc outerLeft outerRight := by
  have hMask : shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j := by
    by_contra h'
    exact h (by simp only [shortRangeIndexDiscardedRate, ite_eq_right h'])
  have hNL : ¬(i.val < left ∧ j.val < left) := fun h' => hMask.2 ⟨hMask.1.1,Or.inr (Or.inl h')⟩
  have hNR : ¬(right < i.val ∧ right < j.val) := fun h' => hMask.2 ⟨hMask.1.1,Or.inr (Or.inr h')⟩
  have hDist := (shortRangeIndexDiscardedRate_ne_zero_dist h).2
  unfold Nat.dist at hDist
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- `universalityperturbation2`: the discarded generator has absolute
row and column mass of order the inverse smaller cutoff. Rigidity and
classical spacing are used only on a larger bulk window surrounding
the cutoff boundary, as in LSY v4 (4.59). -/
theorem shortRangeIndexDiscardedGenerator_absSumBound {left right small large outerLeft outerRight : ℕ}
    (hSmall : 0 < small) (hLeft : outerLeft + large ≤ left) (hRight : right + large ≤ outerRight)
    {scale mesh rigidity : ℝ} (hScale : 0 ≤ scale) (hMesh : 0 < mesh)
    (hError : 4*rigidity ≤ mesh*(small:ℝ)) (z reference : Fin n → ℝ)
    (hRigid : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z i-reference i| ≤ rigidity)
    (hSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference i-reference j|) :
    MatrixAbsSumBound (shortRangeGeneratorMatrix (shortRangeIndexDiscardedRate left right small large scale z))
      (16*scale/(mesh^2*(small:ℝ))) := by
  let A := shortRangeIndexDiscardedRate left right small large scale z
  let C := 4*scale/mesh^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRate := shortRangeIndexDiscardedRate_nonneg left right small large hScale z
  have hZero (i j : Fin n) (_ : i ≠ j) (hd : Nat.dist i.val j.val ≤ small) : A i j = 0 := by
    by_contra h
    exact (shortRangeIndexDiscardedRate_ne_zero_dist h).1.not_ge hd
  have hBound (i j : Fin n) (hd : small < Nat.dist i.val j.val) :
      A i j ≤ C*((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
    by_cases h : A i j = 0
    · rw [h]
      positivity
    let d : ℝ := Nat.dist i.val j.val
    have hdR : (small:ℝ) < d := by
      dsimp only [d]
      exact_mod_cast hd
    have hSmallNonneg : 0 ≤ (small:ℝ) := by positivity
    have hdP : 0 < d := hSmallNonneg.trans_lt hdR
    obtain ⟨hi,hj⟩ := shortRangeIndexDiscardedRate_endpoints_mem hLeft hRight h
    have hAbsolute := abs_abs_sub_abs_le_abs_sub (z i-z j) (reference i-reference j)
    have hDiff : |(z i-z j)-(reference i-reference j)| ≤ 2*rigidity := by
      rw [show (z i-z j)-(reference i-reference j) = (z i-reference i)-(z j-reference j) by ring]
      calc
        _ ≤ |z i-reference i| + |z j-reference j| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (z i-reference i) 0 (z j-reference j)
        _ ≤ _ := by linarith only [hRigid i hi,hRigid j hj]
    have hUpper := (abs_le.mp (hAbsolute.trans hDiff)).1
    have hSpan := hSpacing i j hi hj
    change mesh*d ≤ |reference i-reference j| at hSpan
    have hErr := hError.trans (mul_le_mul_of_nonneg_left hdR.le hMesh.le)
    have hGap : mesh*d/2 ≤ |z i-z j| := by linarith only [hUpper,hSpan,hErr]
    have hGapP : 0 < mesh*d/2 := by positivity
    have hDen : 0 < (z i-z j)^2 := by
      rw [← sq_abs]
      exact sq_pos_of_pos (hGapP.trans_le hGap)
    have hSq := (sq_le_sq₀ hGapP.le (abs_nonneg _)).mpr hGap
    rw [sq_abs] at hSq
    have hInv := (inv_le_inv₀ hDen (sq_pos_of_pos hGapP)).mpr hSq
    unfold A shortRangeIndexDiscardedRate
    split
    · refine (mul_le_mul_of_nonneg_left hInv hScale).trans_eq ?_
      change scale * ((mesh*d/2)^2)⁻¹ = C*(d^2)⁻¹
      simp only [C, div_eq_mul_inv, mul_pow, mul_inv]
      norm_num
      ring
    · positivity
  have h := shortRangeGeneratorMatrix_absSumBound_le_of_dist hSmall A hC hRate
    (shortRangeIndexDiscardedRate_comm left right small large scale z) hZero hBound
  convert h using 1
  simp only [C, div_eq_mul_inv, mul_inv]
  ring

end LevyProbe
