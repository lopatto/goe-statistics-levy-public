module

public import Gaussian.DysonPaddedCentralRanks
public import Mathlib.Algebra.Order.Floor.Semiring

/-! A common bounded discrete chart for arbitrary native center ranks. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Both arbitrary native centers have a consecutive symmetric chart when
the two cumulative ranks of each leave the same positive margin.
The embedded endpoints then coincide in the common padded system. -/
theorem exists_dysonPaddedNativeChartRanks {n : ℕ} (center : Bool → Fin (n+1))
    {p R : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hR : 2 ≤ R)
    (hRank : ∀ b, 2*R ≤ ((center b:Fin (n+1)):ℝ)+p ∧
      2*R ≤ ((n+1:ℕ):ℝ)-((center b:Fin (n+1)):ℝ)-p) :
    ∃ k : ℕ, ∃ lo hi : Bool → Fin (n+1),
      R/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ R ∧
      (∀ b, lo b < center b ∧ center b < hi b ∧
        (lo b:ℝ) = (center b:ℝ)-(k:ℝ) ∧ (hi b:ℝ) = (center b:ℝ)+(k:ℝ)) ∧
      dysonPaddedRank (center true) (lo true) = dysonPaddedRank (center false) (lo false) ∧
      dysonPaddedRank (center true) (hi true) = dysonPaddedRank (center false) (hi false) := by
  let k := ⌊R⌋₊
  have hR₀ : 0 ≤ R := zero_le_two.trans hR
  have hk : (k:ℝ) ≤ R := Nat.floor_le hR₀
  have hK : R/2 ≤ (k:ℝ) := by
    have h := Nat.lt_floor_add_one R
    change R < (k:ℝ)+1 at h
    linarith only [h,hR]
  have hk₀ : 0 < k := by
    exact_mod_cast (by linarith only [hR,hK] : 0 < (k:ℝ))
  have hBelow (b : Bool) : k ≤ (center b).val := by
    have h := (hRank b).1
    have hLe : (k:ℝ) ≤ (center b:ℝ) := by linarith only [h,hR,hk,hp₁]
    exact_mod_cast hLe
  have hAbove (b : Bool) : (center b).val+k < n+1 := by
    have h := (hRank b).2
    have hLe : (center b:ℝ)+(k:ℝ) < ((n+1:ℕ):ℝ) := by linarith only [h,hR,hk,hp₀]
    exact_mod_cast hLe
  let lo (b : Bool) : Fin (n+1) := ⟨(center b).val-k,by have := (center b).isLt; omega⟩
  let hi (b : Bool) : Fin (n+1) := ⟨(center b).val+k,hAbove b⟩
  have hLo (b : Bool) : (lo b:ℝ) = (center b:ℝ)-(k:ℝ) := by
    change (((center b).val-k:ℕ):ℝ) = _
    rw [Nat.cast_sub (hBelow b)]
  have hHi (b : Bool) : (hi b:ℝ) = (center b:ℝ)+(k:ℝ) := by
    change (((center b).val+k:ℕ):ℝ) = _
    push_cast
    rfl
  refine ⟨k,lo,hi,hK,hk,fun b => ⟨?_,?_,hLo b,hHi b⟩,?_,?_⟩
  · change (center b).val-k < (center b).val
    have := hBelow b
    omega
  · change (center b).val < (center b).val+k
    omega
  · apply dysonPaddedRank_eq_of_same_offset
    change (((center true).val-k:ℕ):ℤ)-((center true).val:ℤ) =
      (((center false).val-k:ℕ):ℤ)-((center false).val:ℤ)
    rw [Nat.cast_sub (hBelow true),Nat.cast_sub (hBelow false)]
    ring
  · apply dysonPaddedRank_eq_of_same_offset
    change (((center true).val+k:ℕ):ℤ)-((center true).val:ℤ) =
      (((center false).val+k:ℕ):ℤ)-((center false).val:ℤ)
    push_cast
    ring

end LevyProbe
