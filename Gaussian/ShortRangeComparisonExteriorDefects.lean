module

public import Gaussian.ShortRangeComparisonReciprocalMask
public import Gaussian.ShortRangeOmittedGapCorridor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial bounds on the exterior annular comparison defects. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators

namespace LevyProbe

/-- All edges between the two nested masks obey the lower-gap bound
from the smaller mask's enlarged classical corridor. -/
theorem abs_shortRangeIndexAnnularInverseGap_le_of_corridor
    {n left right small large outerLeft outerRight : ℕ}
    (hMiddle : left ≤ right) (hLeft : outerLeft + small ≤ left) (hRight : right + small ≤ outerRight)
    (hSmall : 0 < small) (z reference : Fin n → ℝ) (hOrder : StrictMono z) {mesh δ : ℝ} (hMesh : 0 < mesh)
    (hError : 4 * δ ≤ mesh * (small : ℝ))
    (hRigid : ∀ k : Fin n, k.val ∈ Icc outerLeft outerRight → |z k - reference k| ≤ δ)
    (hSpacing : ∀ k l : Fin n, k.val ∈ Icc outerLeft outerRight → l.val ∈ Icc outerLeft outerRight →
      mesh * (Nat.dist k.val l.val : ℝ) ≤ |reference k - reference l|) (i j : Fin n) :
    |shortRangeIndexAnnularInverseGap left right small large z i j| ≤ (mesh * (small : ℝ) / 2)⁻¹ := by
  have hPos : 0 < mesh * (small : ℝ) / 2 := by positivity
  unfold shortRangeIndexAnnularInverseGap
  split
  · next h =>
    rw [abs_inv]
    have hGap := abs_particle_gap_ge_of_omitted_classical_corridor h.1.1 hMiddle hLeft hRight h.2 hSmall z reference
      hOrder hMesh.le hError hRigid hSpacing
    exact (inv_le_inv₀ (hPos.trans_le hGap) hPos).mpr hGap
  · simp only [abs_zero]
    exact (inv_pos.mpr hPos).le

/-- Uniform polynomial row bounds avoid any estimate on tiny near
gaps. Only annular reciprocal gaps enter these exterior defects. -/
theorem shortRange_annularDefects_le_of_uniform_gap {n left right small large : ℕ}
    (z f : Fin n → ℝ) {scale B M : ℝ} (hScale : 0 ≤ scale)
    (hCount : scale * (n : ℝ) ≤ 1) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ∀ i, |f i| ≤ M)
    (hFar : ∀ i j, |shortRangeIndexAnnularInverseGap left right small large z i j| ≤ B) (i : Fin n) :
    let far := shortRangeIndexAnnularInverseGap left right small large z
    |scale * shortRangeGenerator (fun j k => (far j k)^2) f i| ≤ 2 * M * B^2 ∧
    |∑ j, far i j| ≤ (n : ℝ) * B := by
  intro far
  have hRow (j : Fin n) : |(far i j)^2 * (f j - f i)| ≤ 2 * M * B^2 := by
    have hV := (abs_sub _ _).trans (add_le_add (hF j) (hF i))
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hSq : (far i j)^2 ≤ B^2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hFar i j)
    exact (mul_le_mul hSq hV (abs_nonneg _) (sq_nonneg B)).trans_eq (by ring)
  constructor
  · rw [abs_mul, abs_of_nonneg hScale, shortRangeGenerator]
    calc
      _ ≤ scale * (∑ j, |(far i j)^2 * (f j - f i)|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale
      _ ≤ scale * (∑ _j : Fin n, 2 * M * B^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hRow j) hScale
      _ = (scale * (n : ℝ)) * (2 * M * B^2) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCount (by positivity : 0 ≤ 2 * M * B^2)
  · calc
      _ ≤ ∑ j, |far i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hFar i j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end LevyProbe
