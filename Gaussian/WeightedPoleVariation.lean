module

public import Gaussian.WeakDiagonalPoint

/-! Relative variation of finite positive Stieltjes sums in the upper half-plane. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The finite Stieltjes sum with the stated real weights. -/
def weightedPoleSum {J : Type*} [Fintype J] (d weight : J → ℝ) (w : ℂ) : ℂ :=
  ∑ j, (weight j : ℂ) * inversePole d w j

/-- The imaginary part is the weighted inverse-square mass times the height. -/
theorem weightedPoleSum_im_eq {J : Type*} [Fintype J] (d weight : J → ℝ) (w : ℂ) :
    (weightedPoleSum d weight w).im =
      w.im * ∑ j, weight j * Complex.normSq (inversePole d w j) := by
  unfold weightedPoleSum
  rw [Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    inversePole_im_eq_height_mul_normSq]
  ring

theorem weightedPoleSum_im_nonneg {J : Type*} [Fintype J] (d weight : J → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ (weightedPoleSum d weight w).im := by
  rw [weightedPoleSum_im_eq]
  exact mul_nonneg hw (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hWeight i) (Complex.normSq_nonneg _))

private theorem norm_inversePole_sub_le {J : Type*} [Fintype J] (d : J → ℝ)
    {w w' : ℂ} (hw' : 0 < w'.im) (hNear : ‖w - w'‖ ≤ w'.im / 2) (j : J) :
    ‖inversePole d w j - inversePole d w' j‖ ≤
      2 * ‖w - w'‖ * Complex.normSq (inversePole d w' j) := by
  let a := (d j : ℂ) - w
  let b := (d j : ℂ) - w'
  have hb : w'.im ≤ ‖b‖ := by
    have h := Complex.abs_im_le_norm b
    rwa [show b.im = -w'.im by simp [b], abs_neg, abs_of_pos hw'] at h
  have hbpos : 0 < ‖b‖ := hw'.trans_le hb
  have hDiff : a - b = -(w - w') := by unfold a b; ring
  have hClose : ‖a - b‖ ≤ ‖b‖ / 2 := by rw [hDiff, norm_neg]; linarith only [hNear,hb]
  have haHalf : ‖b‖ / 2 ≤ ‖a‖ := by
    have h := norm_sub_norm_le b a
    rw [norm_sub_rev b a] at h
    linarith only [hClose,h]
  have ha : a ≠ 0 := norm_pos_iff.mp ((half_pos hbpos).trans_le haHalf)
  have hb' : b ≠ 0 := norm_pos_iff.mp hbpos
  have hInv : ‖a‖⁻¹ ≤ 2 * ‖b‖⁻¹ := by
    exact (inv_anti₀ (half_pos hbpos) haHalf).trans_eq (by rw [inv_div, div_eq_mul_inv])
  have hId : a⁻¹ - b⁻¹ = (w - w') * a⁻¹ * b⁻¹ := by
    field_simp [ha,hb']
    unfold a b
    ring
  change ‖a⁻¹ - b⁻¹‖ ≤ 2 * ‖w - w'‖ * Complex.normSq (b⁻¹)
  rw [hId, norm_mul, norm_mul, norm_inv, norm_inv]
  calc
    _ ≤ ‖w-w'‖ * (2 * ‖b‖⁻¹) * ‖b‖⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (norm_nonneg _)) (by positivity)
    _ = _ := by rw [← Complex.sq_norm, norm_inv]; ring

/-- A move by at most half the base height changes the Stieltjes sum by a
relative amount controlled by its imaginary part at the base point. -/
theorem norm_weightedPoleSum_sub_le {J : Type*} [Fintype J] (d weight : J → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) {w w' : ℂ} (hw' : 0 < w'.im)
    (hNear : ‖w - w'‖ ≤ w'.im / 2) :
    ‖weightedPoleSum d weight w - weightedPoleSum d weight w'‖ ≤
      (2 * ‖w-w'‖ / w'.im) * (weightedPoleSum d weight w').im := by
  rw [weightedPoleSum_im_eq]
  unfold weightedPoleSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖(weight j : ℂ) * (inversePole d w j - inversePole d w' j)‖ := by
      simpa only [mul_sub] using (norm_sum_le Finset.univ fun j =>
        (weight j : ℂ) * (inversePole d w j - inversePole d w' j))
    _ ≤ ∑ j, (2 * ‖w-w'‖) * (weight j * Complex.normSq (inversePole d w' j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_of_nonneg (hWeight j)]
      exact (mul_le_mul_of_nonneg_left (norm_inversePole_sub_le d hw' hNear j) (hWeight j)).trans_eq
        (by ring)
    _ = _ := by rw [← Finset.mul_sum]; field_simp [hw'.ne']

/-- A move by at most a quarter of the height changes the imaginary part
by at most half its base value. -/
theorem weightedPoleSum_im_le_two_im_of_near {J : Type*} [Fintype J]
    (d weight : J → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    {w w' : ℂ} (hw' : 0 < w'.im) (hNear : ‖w - w'‖ ≤ w'.im / 4) :
    (weightedPoleSum d weight w').im ≤ 2 * (weightedPoleSum d weight w).im := by
  have hNorm := norm_weightedPoleSum_sub_le d weight hWeight hw'
    (show ‖w - w'‖ ≤ w'.im / 2 by linarith only [hNear, hw'])
  have hCoef : 2 * ‖w-w'‖ / w'.im ≤ 1/2 := by
    apply (div_le_iff₀ hw').2
    linarith only [hNear]
  have hPos := weightedPoleSum_im_nonneg d weight hWeight hw'.le
  have hIm := (neg_le_abs (weightedPoleSum d weight w - weightedPoleSum d weight w').im).trans
    ((Complex.abs_im_le_norm _).trans (hNorm.trans (mul_le_mul_of_nonneg_right hCoef hPos)))
  rw [Complex.sub_im, neg_sub] at hIm
  linarith only [hIm]

/-- A relative bound at a mesh point extends to nearby actual and physical
spectral parameters using the imaginary part at the target physical point. -/
theorem norm_weightedPoleSum_sub_of_nearby_mesh {J K : Type*} [Fintype J] [Fintype K]
    (d a : J → ℝ) (e b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {z z' w w' : ℂ} (hz' : 0 < z'.im) (hw' : 0 < w'.im)
    (hz : ‖z - z'‖ ≤ z'.im / 2) (hw : ‖w - w'‖ ≤ w'.im / 4)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hMesh : ‖weightedPoleSum d a z' - weightedPoleSum e b w'‖ ≤
      ε * (weightedPoleSum e b w').im) :
    ‖weightedPoleSum d a z - weightedPoleSum e b w‖ ≤
      2 * (ε + (2*‖z-z'‖/z'.im)*(1+ε) + 2*‖w-w'‖/w'.im) *
        (weightedPoleSum e b w).im := by
  let F := weightedPoleSum d a
  let G := weightedPoleSum e b
  let x := 2*‖z-z'‖/z'.im
  let y := 2*‖w-w'‖/w'.im
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hF : ‖F z-F z'‖ ≤ x*(F z').im := norm_weightedPoleSum_sub_le d a ha hz' hz
  have hG : ‖G w'-G w‖ ≤ y*(G w').im := by
    rw [norm_sub_rev]
    exact norm_weightedPoleSum_sub_le e b hb hw' (by linarith only [hw, hw'])
  have hIm : (F z').im ≤ (1+ε)*(G w').im := by
    have he := (le_abs_self (F z'-G w').im).trans
      ((Complex.abs_im_le_norm _).trans hMesh)
    rw [Complex.sub_im] at he
    linarith only [he]
  have hPhysical := weightedPoleSum_im_le_two_im_of_near e b hb hw' hw
  change ‖F z-G w‖ ≤ 2*(ε + x*(1+ε) + y)*(G w).im
  calc
    _ ≤ ‖F z-F z'‖ + ‖F z'-G w'‖ + ‖G w'-G w‖ := by
      rw [show F z-G w = (F z-F z')+(F z'-G w')+(G w'-G w) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ x*((1+ε)*(G w').im) + ε*(G w').im + y*(G w').im :=
      add_le_add (add_le_add (hF.trans (mul_le_mul_of_nonneg_left hIm hx)) hMesh) hG
    _ = (ε + x*(1+ε) + y)*(G w').im := by ring
    _ ≤ (ε + x*(1+ε) + y)*(2*(G w).im) :=
      mul_le_mul_of_nonneg_left hPhysical (by positivity)
    _ = _ := by ring

end LevyProbe
