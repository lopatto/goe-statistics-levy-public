module

public import Gaussian.DeformedShiftVarianceKernelAlgebra

/-! The physical Ward mass supplies the local finite-pole kernel bounds
used in LSY v4 (6.155) and (6.165)–(6.167). -/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The original spectral height gives the strict scaled squared-pole
mass below one for every nonreal point. -/
theorem deformedShiftSubordinatePole_ward_lt_one
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) :
    (t/(n : ℝ))*∑ j, ‖deformedShiftSubordinatePole u t z j‖^2 < 1 := by
  let w := deformedShiftSubordinatePoint u t z
  have hChar : characteristic (eigenvalue u) t w = z := by
    unfold characteristic
    rw [← deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht.le hz]
    unfold w deformedShiftSubordinatePoint
    ring
  have hIm := congrArg Complex.im hChar
  rw [characteristic_im] at hIm
  have hUpper (q : ℂ) (hq : 0 < q.im) : 0 < (deformedShiftSubordinatePoint u t q).im := by
    have hm := (freeStieltjes_isSubordination hn u (E := q.re) ht.le hq).1
    simp only [deformedShiftSubordinatePoint,deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,
      Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hq (mul_nonneg ht.le hm.le)
  have hPos : 0 < z.im/w.im := by
    rcases lt_or_gt_of_ne hz with h | h
    · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
      have hw := hUpper (conj z) hc
      rw [deformedShiftSubordinatePoint_conj u t hz,Complex.conj_im] at hw
      exact div_pos_of_neg_of_neg h (neg_pos.mp hw)
    · exact div_pos h (hUpper z h)
  have hw := deformedShiftSubordinatePoint_im_ne_zero hn u ht.le hz
  have hRate : z.im/w.im = 1-characteristicMass (eigenvalue u) t w := by
    apply (div_eq_iff hw).2
    rw [mul_comm]
    exact hIm.symm
  rw [hRate] at hPos
  simpa only [characteristicMass,Fintype.card_fin,Complex.normSq_eq_norm_sq,
    deformedShiftSubordinatePole,w] using sub_pos.mp hPos

/-- The common Ward envelope bounds the mixed sum of first powers. -/
theorem deformedShiftSubordinatePole_mixed_abs_average_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) :
    (n : ℝ)⁻¹*(∑ j, ‖deformedShiftSubordinatePole u t z j‖*‖deformedShiftSubordinatePole u t z' j‖) ≤ t⁻¹ := by
  let g := deformedShiftSubordinatePole u t
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW (p : ℂ) (hp : p.im ≠ 0) : (n : ℝ)⁻¹*(∑ j, ‖g p j‖^2) ≤ t⁻¹ := by
    rw [← one_div t]
    apply (le_div_iff₀ ht).2
    have h := (deformedShiftSubordinatePole_ward_lt_one hn u ht hp).le
    convert h using 1
    simp only [div_eq_mul_inv]
    ring
  have hPt (j : Fin n) : ‖g z j‖*‖g z' j‖ ≤ (‖g z j‖^2+‖g z' j‖^2)/2 := by
    nlinarith only [sq_nonneg (‖g z j‖-‖g z' j‖)]
  calc
    _ ≤ (n : ℝ)⁻¹*(∑ j, (‖g z j‖^2+‖g z' j‖^2)/2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hPt j) (by positivity)
    _ = ((n : ℝ)⁻¹*(∑ j, ‖g z j‖^2)+(n : ℝ)⁻¹*(∑ j, ‖g z' j‖^2))/2 := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      ring
    _ ≤ _ := by linarith only [hW z hz,hW z' hz']

/-- The first variance-kernel derivative is controlled by the stability
factor, one largest pole, and the mixed Ward mass. -/
theorem norm_deriv_deformedShiftSubordinateProductTrace_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0)
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hS : b ≤ ‖1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖)
    (hG : ∀ j, ‖deformedShiftSubordinatePole u t z j‖ ≤ M) :
    ‖deriv (fun p => deformedShiftSubordinateProductTrace u t p z') z‖ ≤ M/(b*t) := by
  let S := 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  let g := deformedShiftSubordinatePole u t
  have hD := (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z' := z') ht hz).deriv
  rw [hD,norm_mul,norm_inv,Complex.norm_natCast]
  have hPoint (j : Fin n) : ‖(g z j)^2/S*g z' j‖ ≤ (M/b)*(‖g z j‖*‖g z' j‖) := by
    rw [norm_mul,norm_div,norm_pow]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hb hS) (norm_nonneg _)).trans ?_
    calc
      _ ≤ ((M*‖g z j‖)/b)*‖g z' j‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hG j) (norm_nonneg _)) hb.le) (norm_nonneg _)
      _ = _ := by ring
  change (n : ℝ)⁻¹*‖∑ j, (g z j)^2/S*g z' j‖ ≤ _
  calc
    _ ≤ (n : ℝ)⁻¹*(∑ j, (M/b)*(‖g z j‖*‖g z' j‖)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hPoint j)) (by positivity)
    _ = (M/b)*((n : ℝ)⁻¹*(∑ j, ‖g z j‖*‖g z' j‖)) := by rw [← Finset.mul_sum]; ring
    _ ≤ (M/b)*t⁻¹ := mul_le_mul_of_nonneg_left
      (deformedShiftSubordinatePole_mixed_abs_average_le hn u ht hz hz') (div_nonneg hM hb.le)
    _ = _ := by ring

end LevyProbe
