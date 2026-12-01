module

public import Gaussian.ShortRangeClassicalGapCorridor
public import Gaussian.ShortRangeCutoffAdjacency
import Mathlib.Tactic.Linarith

/-! A rigid segment for arbitrary interactions omitted by the LSY cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- `universalityperturbation2`: an omitted edge has a segment of length
at least the cutoff within the enlarged bulk. The two original
endpoints themselves may be arbitrarily far outside that bulk. -/
theorem exists_shortRangeOmittedGap_anchors {n left right radius outerLeft outerRight : ℕ}
    {i j : Fin n} (hij : i < j) (hMiddle : left ≤ right)
    (hLeft : outerLeft+radius ≤ left) (hRight : right+radius ≤ outerRight)
    (hOmit : ¬shortRangeIndexAdjacent left right radius i j) :
    ∃ l r : Fin n, i ≤ l ∧ r ≤ j ∧ l.val ∈ Icc outerLeft outerRight ∧ r.val ∈ Icc outerLeft outerRight ∧
      l.val+radius ≤ r.val := by
  have hD : radius < Nat.dist i.val j.val := lt_of_not_ge fun h => hOmit ⟨hij.ne,Or.inl h⟩
  have hIJ : i.val < j.val := hij
  rw [Nat.dist_eq_sub_of_le hIJ.le] at hD
  have hJ : left ≤ j.val := le_of_not_gt fun hj =>
    hOmit ⟨hij.ne,Or.inr (Or.inl ⟨hIJ.trans hj,hj⟩)⟩
  have hI : i.val ≤ right := le_of_not_gt fun hi =>
    hOmit ⟨hij.ne,Or.inr (Or.inr ⟨hi,hi.trans hIJ⟩)⟩
  let L := max i.val outerLeft
  let R := min j.val outerRight
  have hWidth : L+radius ≤ R := by
    dsimp only [L,R]
    apply le_min <;> omega
  have hRj : R ≤ j.val := min_le_left _ _
  have hLn : L < n := (Nat.le_add_right _ _).trans_lt (hWidth.trans_lt (hRj.trans_lt j.isLt))
  let l : Fin n := ⟨L,hLn⟩
  let r : Fin n := ⟨R,hRj.trans_lt j.isLt⟩
  refine ⟨l,r,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,hWidth⟩
  · change i.val ≤ L
    exact le_max_left _ _
  · change R ≤ j.val
    exact hRj
  · change outerLeft ≤ L
    exact le_max_right _ _
  · change L ≤ outerRight
    exact ((Nat.le_add_right _ _).trans hWidth).trans (min_le_right _ _)
  · change outerLeft ≤ R
    exact (le_max_right i.val _).trans ((Nat.le_add_right _ _).trans hWidth)
  · change R ≤ outerRight
    exact min_le_right _ _

/-- `universalityperturbation2`: classical lower spacings and rigidity in
the enlarged bulk give a uniform lower gap bound on every omitted
interaction. This applies to the full drift omitted in (3.45)–(3.46),
including interactions with labels outside the rigid region. -/
theorem abs_particle_gap_ge_of_omitted_classical_corridor {n left right radius outerLeft outerRight : ℕ}
    {i j : Fin n} (hij : i ≠ j) (hMiddle : left ≤ right)
    (hLeft : outerLeft+radius ≤ left) (hRight : right+radius ≤ outerRight)
    (hOmit : ¬shortRangeIndexAdjacent left right radius i j) (hRadius : 0 < radius)
    (z reference : Fin n → ℝ) (hOrder : StrictMono z) {mesh error : ℝ} (hMesh : 0 ≤ mesh)
    (hError : 4*error ≤ mesh*(radius:ℝ))
    (hRigid : ∀ k : Fin n, k.val ∈ Icc outerLeft outerRight → |z k-reference k| ≤ error)
    (hSpacing : ∀ k l : Fin n, k.val ∈ Icc outerLeft outerRight → l.val ∈ Icc outerLeft outerRight →
      mesh*(Nat.dist k.val l.val : ℝ) ≤ |reference k-reference l|) :
    mesh*(radius:ℝ)/2 ≤ |z i-z j| := by
  have hOne (i j : Fin n) (hij : i < j) (hOmit : ¬shortRangeIndexAdjacent left right radius i j) :
      mesh*(radius:ℝ)/2 ≤ |z i-z j| := by
    obtain ⟨l,r,hi,hj,hl,hr,hWide⟩ := exists_shortRangeOmittedGap_anchors hij hMiddle hLeft hRight hOmit
    have hlr : l < r := by change l.val < r.val; omega
    have hDist : (radius:ℝ) ≤ (Nat.dist l.val r.val : ℝ) := by
      rw [Nat.dist_eq_sub_of_le hlr.le]
      exact_mod_cast Nat.le_sub_of_add_le (by rwa [Nat.add_comm] : radius+l.val ≤ r.val)
    have hRel := (mul_le_mul_of_nonneg_left hDist hMesh).trans (hSpacing l r hl hr)
    have hAbs := (abs_abs_particle_gap_sub_reference_le z reference l r).trans (add_le_add (hRigid l hl) (hRigid r hr))
    have hLower := (abs_le.mp hAbs).1
    have hGap : mesh*(radius:ℝ)/2 ≤ |z l-z r| := by linarith only [hRel,hLower,hError]
    have hFull : |z l-z r| ≤ |z i-z j| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hOrder hlr).le), abs_of_nonpos (sub_nonpos.mpr (hOrder hij).le)]
      linarith only [hOrder.monotone hi,hOrder.monotone hj]
    exact hGap.trans hFull
  rcases lt_or_gt_of_ne hij with h | h
  · exact hOne i j h hOmit
  · rw [abs_sub_comm]
    exact hOne j i h (fun h' => hOmit ((shortRangeIndexAdjacent_comm left right radius j i).mp h'))

end LevyProbe
