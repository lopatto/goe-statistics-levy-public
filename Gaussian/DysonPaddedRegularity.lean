module

public import Gaussian.DysonPaddedDilation

/-! Distant start ghosts preserve the full native Poisson rectangle. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- A ghost start is at least the prescribed outer distance from zero. -/
theorem abs_dysonPaddedStart_ghost_ge {n : ℕ} (center : Fin (n+1))
    {outer gap : ℝ} (hOuter : 0 ≤ outer) (hGap : 0 ≤ gap) (d : Fin (n+1) → ℝ) (k : Fin n) :
    outer ≤ |dysonPaddedStart center outer gap d (dysonPaddedGhostRank center k)| := by
  let j := dysonPaddedGhostRank center k
  have hNot : j ∉ dysonPaddedNativeRanks center := by
    have h : j ∈ range (dysonPaddedGhostRank center) := ⟨k,rfl⟩
    rwa [range_dysonPaddedGhostRank] at h
  rcases dysonPaddedGhostRank_side center j hNot with hL | hR
  · have h := dysonPaddedStart_left_le center outer hGap d hL
    exact (by linarith only [h] : outer ≤ -dysonPaddedStart center outer gap d j).trans (neg_le_abs _)
  · exact (le_dysonPaddedStart_right center outer hGap d hR).trans (le_abs_self _)

/-- At every point of the native regularity rectangle, the compressed
padded spectrum has the same local trace lower bound and an explicit
remote-atom upper error. -/
theorem im_stieltjesVector_dysonPaddedStart_dilated_bounds {n : ℕ} (center : Fin (n+1))
    (d : Fin (n+1) → ℝ) {outer gap K lower upper : ℝ}
    (hOuter : 0 ≤ outer) (hGap : 0 ≤ gap) (hDist : K < outer)
    (z : ℂ) (hz : 0 ≤ z.im) (hZ : |z.re| ≤ K)
    (hLower : lower ≤ (stieltjesVector d z).im) (hUpper : (stieltjesVector d z).im ≤ upper) :
    let a := dysonPaddedEnergyScale n
    let m := stieltjesVector (a • dysonPaddedStart center outer gap d) ((a:ℂ)*z)
    lower ≤ m.im ∧ m.im ≤ upper + ((n:ℝ)/((n+1:ℕ):ℝ))*(z.im/(outer-K)^2) := by
  intro a m
  let y := dysonPaddedStart center outer gap d
  let δ := outer-K
  have hδ : 0 < δ := sub_pos.2 hDist
  have hG (i : Fin n) : δ ≤ |y (dysonPaddedGhostRank center i)-z.re| := calc
    _ ≤ |y (dysonPaddedGhostRank center i)|-|z.re| :=
      sub_le_sub (abs_dysonPaddedStart_ghost_ge center hOuter hGap d i) hZ
    _ ≤ _ := abs_sub_abs_le_abs_sub _ _
  have hNative : y ∘ dysonPaddedRank center = d := funext fun i => dysonPaddedStart_native center outer gap d i
  have hExact := stieltjesVector_dysonPadded_dilated_eq center y z
  change m = _ at hExact
  rw [hNative] at hExact
  have hIm := im_dysonPaddedGhostTrace_bounds center y z hz hδ hG
  have ha := dysonPaddedEnergyScale_pos n
  have hR : a⁻¹*((n:ℝ)/((2*n+1:ℕ):ℝ)) = (n:ℝ)/((n+1:ℕ):ℝ) := by
    dsimp [a,dysonPaddedEnergyScale]
    have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
    have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    field_simp
  rw [hExact,Complex.add_im,← Complex.ofReal_inv,Complex.im_ofReal_mul]
  exact ⟨hLower.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hIm.1)),
    add_le_add hUpper (by rw [← hR,mul_assoc]; exact mul_le_mul_of_nonneg_left hIm.2 (by positivity))⟩

end LevyProbe
