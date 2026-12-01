module

public import Gaussian.ShortRangeOmittedScales
public import Gaussian.ShortRangeFiniteSpeedBulkMargins
public import Mathlib.Data.Nat.Dist

/-! The measured fixed-fraction classical window is an exact integer band. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The symmetric native chart bounds guarantee that the rounded interior
band fits on both sides of the actual origin. Its cardinal width is exact
and has the same lower power as the real fixed-fraction window. -/
theorem shortRange_wide_rankBand_geometry {n k : ℕ} (lo hi origin : Fin n)
    (hLo : (lo.val:ℝ) = (origin.val:ℝ)-(k:ℝ))
    (hHi : (hi.val:ℝ) = (origin.val:ℝ)+(k:ℝ))
    {width lower : ℝ} (hW : 2 ≤ width) (hLower : lower ≤ width) (hWk : width ≤ (k:ℝ)) :
    let K := ⌊width⌋₊
    K ≤ origin.val ∧ origin.val+K < n ∧ lower/2 ≤ (K:ℝ) ∧
      ∀ j : Fin n, |(j.val:ℝ)-(origin.val:ℝ)| ≤ width ↔
        j.val ∈ Icc (origin.val-K) (origin.val+K) := by
  intro K
  have hkL : k ≤ origin.val := by
    have h : (k:ℝ) ≤ (origin.val:ℝ) := by linarith only [hLo,Nat.cast_nonneg (α:=ℝ) lo.val]
    exact_mod_cast h
  have hkR : origin.val+k < n := by exact_mod_cast (show (origin.val:ℝ)+(k:ℝ) < (n:ℝ) by
    rw [← hHi]
    exact_mod_cast hi.isLt)
  have hK : K ≤ k := by
    have h : (K:ℝ) ≤ (k:ℝ) := (Nat.floor_le (zero_le_two.trans hW)).trans hWk
    exact_mod_cast h
  have hLower' : lower/2 ≤ (K:ℝ) :=
    (div_le_div_of_nonneg_right hLower (by norm_num)).trans (half_le_natFloor_of_two_le hW)
  have hAbs (j : Fin n) : |(j.val:ℝ)-(origin.val:ℝ)| = (Nat.dist j.val origin.val:ℝ) := by
    by_cases hj : j.val ≤ origin.val
    · have hs : (j.val:ℝ) ≤ (origin.val:ℝ) := by exact_mod_cast hj
      rw [abs_of_nonpos (sub_nonpos.mpr hs),Nat.dist_eq_sub_of_le hj,Nat.cast_sub hj,neg_sub]
    · have hj' := le_of_lt (lt_of_not_ge hj)
      have hs : (origin.val:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hj'
      rw [abs_of_nonneg (sub_nonneg.mpr hs),Nat.dist_eq_sub_of_le_right hj',Nat.cast_sub hj']
  refine ⟨hK.trans hkL,(Nat.add_le_add_left hK _).trans_lt hkR,hLower',?_⟩
  intro j
  rw [hAbs]
  have hEq : (Nat.dist j.val origin.val:ℝ) ≤ width ↔ Nat.dist j.val origin.val ≤ K := by
    exact ⟨Nat.le_floor,fun hf => (show (Nat.dist j.val origin.val:ℝ) ≤ (K:ℝ) by exact_mod_cast hf).trans
      (Nat.floor_le (zero_le_two.trans hW))⟩
  rw [hEq]
  simp only [mem_Icc]
  have hCan := hK.trans hkL
  unfold Nat.dist
  omega

end LevyProbe
