module

public import Gaussian.ShortRangeWideRankBand

/-! Recover the actual two endpoints of the selected wide classical interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The selected contiguous interval and the natural floor band have the
same boundary labels. This identifies the two far ranks for omission. -/
theorem shortRange_wide_rankEndpoints {n k : ℕ} (lo hi origin il iu : Fin n)
    (hLo : (lo.val:ℝ) = (origin.val:ℝ)-(k:ℝ))
    (hHi : (hi.val:ℝ) = (origin.val:ℝ)+(k:ℝ))
    {width : ℝ} (hW : 2 ≤ width) (hWk : width ≤ (k:ℝ))
    (hBand : ∀ i : Fin n, i ∈ Icc il iu ↔ |(i.val:ℝ)-(origin.val:ℝ)| ≤ width) :
    let K := ⌊width⌋₊
    il.val = origin.val-K ∧ iu.val = origin.val+K ∧
      Nat.dist il.val origin.val = K ∧ Nat.dist iu.val origin.val = K := by
  intro K
  obtain ⟨hK,hn,_,hMem⟩ := shortRange_wide_rankBand_geometry lo hi origin hLo hHi hW hW hWk
  have hEq (j : Fin n) : j ∈ Icc il iu ↔ j.val ∈ Icc (origin.val-K) (origin.val+K) :=
    (hBand j).trans (hMem j)
  have hInside : origin ∈ Icc il iu := (hBand origin).mpr (by simpa using zero_le_two.trans hW)
  have hOrd : il ≤ iu := hInside.1.trans hInside.2
  let a : Fin n := ⟨origin.val-K,by omega⟩
  let b : Fin n := ⟨origin.val+K,hn⟩
  have ha : a ∈ Icc il iu := (hEq a).mpr ⟨le_rfl,by dsimp only [a]; omega⟩
  have hb : b ∈ Icc il iu := (hEq b).mpr ⟨by dsimp only [b]; omega,le_rfl⟩
  have hil := (hEq il).mp (left_mem_Icc.mpr hOrd)
  have hiu := (hEq iu).mp (right_mem_Icc.mpr hOrd)
  have hA : il.val = origin.val-K := le_antisymm ha.1 hil.1
  have hB : iu.val = origin.val+K := le_antisymm hiu.2 hb.2
  refine ⟨hA,hB,?_,?_⟩
  · rw [hA,Nat.dist_eq_sub_of_le (Nat.sub_le ..)]
    omega
  · rw [hB,Nat.dist_eq_sub_of_le_right (Nat.le_add_right ..)]
    omega

end LevyProbe
