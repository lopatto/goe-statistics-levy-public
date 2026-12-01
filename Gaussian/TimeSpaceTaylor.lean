module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Taylor.Basic

/-! A forward time and spatial second-order Taylor increment. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private theorem abs_sub_linear_time_le {f f' f'' : ℝ → ℝ} {t T M : ℝ} (htT : t ≤ T)
    (hF : ∀ s ∈ Icc t T, HasDerivAt f (f' s) s)
    (hF' : ∀ s ∈ Icc t T, HasDerivAt f' (f'' s) s)
    (hBound : ∀ s ∈ Icc t T, |f'' s| ≤ M) :
    |f T - f t - f' t*(T-t)| ≤ M*(T-t)^2 := by
  have ht : t ∈ Icc t T := ⟨le_rfl, htT⟩
  have hT : T ∈ Icc t T := ⟨htT, le_rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hBound t ht)
  have hFirst (s : ℝ) (hs : s ∈ Icc t T) : |f' s - f' t| ≤ M*(T-t) := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hF' y hy).hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hBound y hy)
      (convex_Icc t T) ht hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hM)
  let g (s : ℝ) := f s - f t - f' t*(s-t)
  have hg (s : ℝ) (hs : s ∈ Icc t T) : HasDerivAt g (f' s-f' t) s := by
    have hLinear : HasDerivAt (fun y => f' t*(y-t)) (f' t) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const t).const_mul (f' t)
    exact (((hF s hs).sub_const (f t)).sub hLinear).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun _ => rfl))
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg s hs).hasDerivWithinAt)
    (fun s hs => by simpa only [Real.norm_eq_abs] using hFirst s hs)
    (convex_Icc t T) ht hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at H
  have hZero : g t = 0 := by simp [g]
  rw [hZero, sub_zero, mul_assoc, ← pow_two] at H
  exact H

/-- A mesh increment consists of a linear time term and the spatial terms
through order two. The error is controlled by one pure time, one mixed and
one pure spatial derivative bound along the relevant segments. -/
theorem abs_time_space_taylorRemainder_le {f ft ftt ftx : ℝ → ℝ → ℝ}
    {t T x y Mtt Mtx Mxxx : ℝ} (htT : t ≤ T)
    (hTime : ∀ s ∈ Icc t T, HasDerivAt (fun r => f r y) (ft s y) s)
    (hTime₂ : ∀ s ∈ Icc t T, HasDerivAt (fun r => ft r y) (ftt s y) s)
    (hTimeSpace : ∀ z ∈ uIcc x y, HasDerivAt (ft t) (ftx t z) z)
    (hSpace : ContDiff ℝ 3 (f t))
    (hTT : ∀ s ∈ Icc t T, |ftt s y| ≤ Mtt)
    (hTX : ∀ z ∈ uIcc x y, |ftx t z| ≤ Mtx)
    (hXXX : ∀ z ∈ uIcc x y, |iteratedDeriv 3 (f t) z| ≤ Mxxx) :
    |f T y - f t x - ft t x*(T-t) - deriv (f t) x*(y-x) -
        deriv (deriv (f t)) x*(y-x)^2/2| ≤
      Mtt*(T-t)^2 + Mtx*(T-t)*|y-x| + Mxxx*|y-x|^3/6 := by
  let A := f T y - f t y - ft t y*(T-t)
  let B := (ft t y-ft t x)*(T-t)
  let C := f t y-f t x-deriv (f t) x*(y-x)-deriv (deriv (f t)) x*(y-x)^2/2
  have hA : |A| ≤ Mtt*(T-t)^2 := abs_sub_linear_time_le htT hTime hTime₂ hTT
  have hB : |B| ≤ Mtx*(T-t)*|y-x| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hTimeSpace z hz).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hTX z hz)
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at H
    rw [show |B| = |ft t y-ft t x| * (T-t) by
      dsimp only [B]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr htT)]]
    exact (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr htT)).trans_eq (by ring)
  have hC : |C| ≤ Mxxx*|y-x|^3/6 := by
    have H := TauCeti.abs_sub_taylorWithinEval_le (n := 2) (x₀ := x) (x := y)
      (fun _ _ => hSpace.contDiffAt) (fun z hz => hXXX z (uIoo_subset_uIcc_self hz))
    rw [TauCeti.taylorWithinEval_univ_two] at H
    have hPoly : C = f t y - (f t x + deriv (f t) x*(y-x) +
        1/2 * deriv (deriv (f t)) x*(y-x)^2) := by dsimp only [C]; ring
    rw [hPoly]
    norm_num [Nat.factorial] at H ⊢
    exact H
  rw [show f T y - f t x - ft t x*(T-t) - deriv (f t) x*(y-x) -
      deriv (deriv (f t)) x*(y-x)^2/2 = A+B+C by dsimp only [A, B, C]; ring]
  exact ((abs_add_le (A+B) C).trans (add_le_add_left (abs_add_le A B) _)).trans
    (add_le_add (add_le_add hA hB) hC)

end LevyProbe
