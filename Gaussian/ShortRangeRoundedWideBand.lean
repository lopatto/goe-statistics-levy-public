module

public import Gaussian.FiniteAbsRankWindow
import Mathlib.Algebra.Order.Floor.Semiring

/-! A deterministic symmetric auxiliary cutoff band inside a measured wide chart. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The ceiling of the physical wide band fits inside its two rank margins.
Choosing a fixed width fraction at most one quarter keeps its cutoff inside
one half of the original wide band. -/
theorem exists_shortRange_roundedWideBand {n : ℕ} (origin : Fin n) {W q : ℝ}
    (hW : 1 ≤ W) (_hq : 0 ≤ q) (hq₁ : q ≤ 1/4)
    (hLeft : W ≤ (origin.val:ℝ)) (hRight : W ≤ ((n-1-origin.val:ℕ):ℝ)) :
    ∃ k₀ : ℕ, ∃ lo hi : Fin n, W ≤ (k₀:ℝ) ∧ q*(k₀:ℝ) ≤ W/2 ∧
      (lo.val:ℝ) = (origin.val:ℝ)-(k₀:ℝ) ∧
      (hi.val:ℝ) = (origin.val:ℝ)+(k₀:ℝ) := by
  let k := ⌈W⌉₊
  have hL : k ≤ origin.val := Nat.ceil_le.mpr hLeft
  have hR : k ≤ n-1-origin.val := Nat.ceil_le.mpr hRight
  have hH : origin.val+k < n := by omega
  let lo : Fin n := ⟨origin.val-k,(Nat.sub_le _ _).trans_lt origin.isLt⟩
  let hi : Fin n := ⟨origin.val+k,hH⟩
  have hk : (k:ℝ) ≤ 2*W := by
    have h := (Nat.ceil_lt_add_one ((by norm_num : (0:ℝ) ≤ 1).trans hW)).le
    dsimp only [k]
    linarith only [h,hW]
  refine ⟨k,lo,hi,Nat.le_ceil _,?_,?_,?_⟩
  · calc
      q*(k:ℝ) ≤ (1/4)*(k:ℝ) := mul_le_mul_of_nonneg_right hq₁ (Nat.cast_nonneg _)
      _ ≤ (1/4)*(2*W) := mul_le_mul_of_nonneg_left hk (by norm_num)
      _ = W/2 := by ring
  · exact Nat.cast_sub hL
  · exact Nat.cast_add _ _

/-- A chart spanning energies at least (aG) to either side supplies the
necessary rank space for the auxiliary rounded band. -/
theorem shortRange_roundedWideBand_margins {n : ℕ} {lo hi origin : Fin n}
    (hOrigin : origin ∈ Icc lo hi) {ψ : ℝ → ℝ} {aG L W : ℝ}
    (hL : 0 < L) (hEnd : ψ lo ≤ -aG ∧ aG ≤ ψ hi) (hPos : 0 < aG)
    (hCenter : ψ origin = 0)
    (hLip : ∀ i ∈ Icc (lo:ℝ) (hi:ℝ), ∀ j ∈ Icc (lo:ℝ) (hi:ℝ),
      |ψ i-ψ j| ≤ (L/(n:ℝ))*|i-j|)
    (hW : (L/(n:ℝ))*W ≤ aG) :
    W ≤ (origin.val:ℝ) ∧ W ≤ ((n-1-origin.val:ℕ):ℝ) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt origin.isLt)
  have h₁ : (lo:ℝ) ≤ (origin:ℝ) := by exact_mod_cast hOrigin.1
  have h₂ : (origin:ℝ) ≤ (hi:ℝ) := by exact_mod_cast hOrigin.2
  have hL' := hLip origin ⟨h₁,h₂⟩ lo ⟨le_rfl,h₁.trans h₂⟩
  have hR' := hLip hi ⟨h₁.trans h₂,le_rfl⟩ origin ⟨h₁,h₂⟩
  rw [hCenter,zero_sub,abs_neg,abs_of_nonpos (hEnd.1.trans (neg_nonpos.mpr hPos.le)),
    abs_of_nonneg (sub_nonneg.mpr h₁)] at hL'
  rw [hCenter,sub_zero,abs_of_nonneg (hPos.le.trans hEnd.2),
    abs_of_nonneg (sub_nonneg.mpr h₂)] at hR'
  have hu : W ≤ (origin:ℝ)-(lo:ℝ) := by
    apply le_of_mul_le_mul_left _ (div_pos hL hN)
    exact hW.trans ((show aG ≤ -ψ lo by linarith only [hEnd.1]).trans hL')
  have hv : W ≤ (hi:ℝ)-(origin:ℝ) := by
    apply le_of_mul_le_mul_left _ (div_pos hL hN)
    exact hW.trans (hEnd.2.trans hR')
  have hlo : 0 ≤ (lo:ℝ) := Nat.cast_nonneg _
  have hhi : hi.val ≤ n-1 := by omega
  have hhi' : (hi:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast hhi
  have ho : origin.val ≤ n-1 := by omega
  refine ⟨hu.trans (sub_le_self _ hlo),hv.trans ?_⟩
  rw [Nat.cast_sub ho]
  exact sub_le_sub_right hhi' _

end LevyProbe
