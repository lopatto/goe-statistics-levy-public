module

public import Gaussian.DeformedShiftSubordinatePole

/-! The finite-pole identities of LSY v4 Proposition 6.12. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LevyProbe

/-- The product trace of the physical subordination poles. -/
def deformedShiftSubordinateProductTrace {n : ℕ} (u : UpperEntries n) (t : ℝ) (z z' : ℂ) : ℂ :=
  (n : ℂ)⁻¹*∑ j, deformedShiftSubordinatePole u t z j*deformedShiftSubordinatePole u t z' j

theorem deformedShiftSubordinatePoint_ne_of_ne {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    deformedShiftSubordinatePoint u t z ≠ deformedShiftSubordinatePoint u t z' := by
  intro h
  have hM : deformedFreeStieltjesComplex u t z = deformedFreeStieltjesComplex u t z' := by
    rw [deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht hz,
      deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht hz',h]
  unfold deformedShiftSubordinatePoint at h
  rw [hM] at h
  exact hne (add_right_cancel h)

/-- Partial fractions express the product trace as the free-transform
increment divided by the characteristic-point increment. -/
theorem deformedShiftSubordinateProductTrace_eq_dividedDifference {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ}
    (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    deformedShiftSubordinateProductTrace u t z z' =
      (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t z')/
        (z-z'+(t : ℂ)*(deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t z')) := by
  let w := deformedShiftSubordinatePoint u t z
  let w' := deformedShiftSubordinatePoint u t z'
  let g := deformedShiftSubordinatePole u t z
  let g' := deformedShiftSubordinatePole u t z'
  have hDiff : z-z'+(t : ℂ)*(deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t z') = w-w' := by
    dsimp only [w,w',deformedShiftSubordinatePoint]
    ring
  have h₀ : w-w' ≠ 0 := sub_ne_zero.mpr (deformedShiftSubordinatePoint_ne_of_ne hn u ht hz hz' hne)
  have hPole (j : Fin n) : (eigenvalue u j : ℂ)-w ≠ 0 := by
    intro h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht hz
      (by simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] using congrArg Complex.im h)
  have hPole' (j : Fin n) : (eigenvalue u j : ℂ)-w' ≠ 0 := by
    intro h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht hz'
      (by simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] using congrArg Complex.im h)
  have hFrac (j : Fin n) : g j-g' j = (w-w')*(g j*g' j) := by
    change ((eigenvalue u j : ℂ)-w)⁻¹-((eigenvalue u j : ℂ)-w')⁻¹ =
      (w-w')*(((eigenvalue u j : ℂ)-w)⁻¹*((eigenvalue u j : ℂ)-w')⁻¹)
    field_simp [hPole j,hPole' j]
    ring
  rw [hDiff,deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht hz,
    deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht hz']
  simp only [stieltjesVector,Fintype.card_fin]
  change (n : ℂ)⁻¹*∑ j, g j*g' j = ((n : ℂ)⁻¹*(∑ j, g j)-(n : ℂ)⁻¹*(∑ j, g' j))/(w-w')
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp only [hFrac, ← Finset.mul_sum]
  field_simp [h₀]

/-- The first derivative of the product trace has the single stability
factor in the first variable. This formula also holds at coinciding parameters. -/
theorem hasDerivAt_deformedShiftSubordinateProductTrace_first {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun q => deformedShiftSubordinateProductTrace u t q z')
      ((n : ℂ)⁻¹*∑ j, ((deformedShiftSubordinatePole u t z j)^2/
        (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z))*deformedShiftSubordinatePole u t z' j) z := by
  unfold deformedShiftSubordinateProductTrace
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_deformedShiftSubordinatePole hn u ht hz j).mul_const _).const_mul _

/-- Proposition 6.12 in the physical finite-size normalization. -/
theorem hasDerivAt_deformedFreeStieltjes_subordinate_dividedDifference_first
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z z' : ℂ}
    (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    HasDerivAt (fun v => (deformedFreeStieltjesComplex u t v-deformedFreeStieltjesComplex u t z')/
      (v-z'+(t : ℂ)*(deformedFreeStieltjesComplex u t v-deformedFreeStieltjesComplex u t z')))
      ((n : ℂ)⁻¹*∑ j, ((deformedShiftSubordinatePole u t z j)^2/
        (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z))*deformedShiftSubordinatePole u t z' j) z := by
  have ho : IsOpen {v : ℂ | v.im ≠ 0} := Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hp : IsOpen ({z'}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  refine (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z' := z') ht hz).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz,hp.mem_nhds hne] with v hv hne'
  exact (deformedShiftSubordinateProductTrace_eq_dividedDifference hn u ht.le hv hz' hne').symm

/-- The mixed derivative introduces the stability factors of both variables. -/
theorem hasDerivAt_deriv_deformedShiftSubordinateProductTrace {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) :
    let P (q : ℂ) (j : Fin n) := (deformedShiftSubordinatePole u t q j)^2/
      (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t q)
    HasDerivAt (fun v => deriv (fun q => deformedShiftSubordinateProductTrace u t q v) z)
      ((n : ℂ)⁻¹*∑ j, P z j*P z' j) z' := by
  intro P
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_deformedShiftSubordinatePole hn u ht hz' j).const_mul (P z j)).const_mul ((n : ℂ)⁻¹)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  exact (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z' := v) ht hz).deriv

end LevyProbe
