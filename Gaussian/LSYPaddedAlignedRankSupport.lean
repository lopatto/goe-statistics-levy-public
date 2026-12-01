module

public import Gaussian.LSYPaddedShiftPrimitiveLocalization
public import Gaussian.LSYPaddedShiftSampling
public import Gaussian.DysonPaddedBroadLower
public import Gaussian.ShortRangeIndexSobolev

/-! Both native supports occupy the same padded active rank set. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Exact native boundary offsets give the same padded midpoint block
for any two native center ranks, including the even native parity. -/
theorem map_Icc_dysonPaddedRank_eq_shortRangeIndexBlock {n k : ℕ}
    (center lo hi : Fin (n+1)) (hLo : (lo:ℝ) = (center:ℝ)-(k:ℝ))
    (hHi : (hi:ℝ) = (center:ℝ)+(k:ℝ)) :
    (Finset.Icc lo hi).map (dysonPaddedRank center).toEmbedding =
      shortRangeIndexBlock (dysonPaddedMiddle n) k := by
  have hkC : k ≤ center.val := by
    exact_mod_cast (show (k:ℝ) ≤ (center:ℝ) by linarith only [hLo,Nat.cast_nonneg (α:=ℝ) lo.val])
  have hkN : k ≤ n := hkC.trans (by have := center.isLt; omega)
  have hPadLo : (dysonPaddedRank center lo).val = n-k := by
    have h := dysonPaddedRank_real_sub_eq center lo center
    rw [dysonPaddedRank_center,hLo] at h
    exact_mod_cast (show (dysonPaddedRank center lo:ℝ)=((n-k:ℕ):ℝ) by
      rw [Nat.cast_sub hkN]
      linarith only [h])
  have hPadHi : (dysonPaddedRank center hi).val = n+k := by
    have h := dysonPaddedRank_real_sub_eq center hi center
    rw [dysonPaddedRank_center,hHi] at h
    exact_mod_cast (show (dysonPaddedRank center hi:ℝ)=((n+k:ℕ):ℝ) by
      rw [Nat.cast_add]
      linarith only [h])
  rw [map_Icc_dysonPaddedRank]
  ext i
  simp only [Finset.mem_Icc,shortRangeIndexBlock,Finset.mem_filter,Finset.mem_univ,true_and]
  change (dysonPaddedRank center lo).val ≤ i.val ∧ i.val ≤ (dysonPaddedRank center hi).val ↔
    Nat.dist n i.val ≤ k
  rw [hPadLo,hPadHi]
  unfold Nat.dist
  omega

/-- A bracket with room for the worst allowed translation eliminates
every native label outside its two selected boundary ranks. -/
theorem abs_unfolded_shifted_coordinate_gt_of_outside_rank_interval
    {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (lo hi : Fin n)
    {a E S B shift : ℝ} (ha : 0 ≤ a) (hShift : |shift| ≤ B)
    (hL : a*(x lo-E)+B < -S) (hU : S < a*(x hi-E)-B) :
    ∀ i ∉ Finset.Icc lo hi, S < |a*(x i-E)+shift| := by
  have hMono : Monotone (fun i => a*(x i-E)+shift) := fun i j hij =>
    add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right (hx hij) E) ha) _
  intro i hi'
  have hOutside : i < lo ∨ hi < i := by simpa only [Finset.mem_Icc,not_and_or,not_le] using hi'
  rcases hOutside with hi' | hi'
  · have h := (hMono hi'.le).trans_lt (by linarith only [hL,(abs_le.mp hShift).2] :
      a*(x lo-E)+shift < -S)
    exact (show S < -(a*(x i-E)+shift) by linarith only [h]).trans_le (neg_le_abs _)
  · have h := (by linarith only [hU,(abs_le.mp hShift).1] :
      S < a*(x hi-E)+shift).trans_le (hMono hi'.le)
    exact h.trans_le (le_abs_self _)

end LevyProbe
