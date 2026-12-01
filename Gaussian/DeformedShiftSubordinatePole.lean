module

public import Gaussian.DeformedShiftFreeStieltjes
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact subordination poles and stability on the spectral domains of the deformed variance kernel. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators ComplexConjugate Topology

namespace LevyProbe

/-- The complex characteristic point `z + t m_fc,t(z)`, on both half-planes. -/
def deformedShiftSubordinatePoint {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) : ℂ :=
  z+(t : ℂ)*deformedFreeStieltjesComplex u t z

/-- The finite-empirical poles (g_j) for the deformed variance kernel. -/
def deformedShiftSubordinatePole {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) (j : Fin n) : ℂ :=
  inversePole (eigenvalue u) (deformedShiftSubordinatePoint u t z) j

/-- The averaged squared pole (R_2(z)) in the source stability factor. -/
def deformedShiftSubordinatePoleSquareMean {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹*∑ j, (deformedShiftSubordinatePole u t z j)^2

theorem deformedShiftSubordinatePoint_conj {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftSubordinatePoint u t (conj z) = conj (deformedShiftSubordinatePoint u t z) := by
  simp only [deformedShiftSubordinatePoint,deformedFreeStieltjesComplex_conj_of_im_ne_zero u t hz,
    map_add,map_mul,Complex.conj_ofReal]

private theorem deformedShiftSubordinatePoint_im_pos {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    0 < (deformedShiftSubordinatePoint u t z).im := by
  have h := (freeStieltjes_isSubordination hn u (E := z.re) ht hz).1
  simp only [deformedShiftSubordinatePoint,deformedFreeStieltjesComplex_of_im_nonneg u t hz.le,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact add_pos_of_pos_of_nonneg hz (mul_nonneg ht h.le)

theorem deformedShiftSubordinatePoint_im_ne_zero {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    (deformedShiftSubordinatePoint u t z).im ≠ 0 := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hw := deformedShiftSubordinatePoint_im_pos hn u ht hc
    rw [deformedShiftSubordinatePoint_conj u t hz,Complex.conj_im] at hw
    exact (neg_pos.mp hw).ne
  · exact (deformedShiftSubordinatePoint_im_pos hn u ht h).ne'

/-- The two-half-plane physical transform is the initial finite Stieltjes
transform evaluated at the complex subordinate point. -/
theorem deformedFreeStieltjesComplex_eq_stieltjesVector {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    deformedFreeStieltjesComplex u t z = stieltjesVector (eigenvalue u) (deformedShiftSubordinatePoint u t z) := by
  have hUpper (q : ℂ) (hq : 0 < q.im) :
      deformedFreeStieltjesComplex u t q =
        stieltjesVector (eigenvalue u) (deformedShiftSubordinatePoint u t q) := by
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,
      freeStieltjes_eq_stieltjesVector_subordinatePoint hn u ht hq]
    congr 1
    simp only [subordinatePoint,deformedShiftSubordinatePoint,
      deformedFreeStieltjesComplex_of_im_nonneg u t hq.le,Complex.re_add_im]
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have he := hUpper (conj z) hc
    rw [deformedFreeStieltjesComplex_conj_of_im_ne_zero u t hz,
      deformedShiftSubordinatePoint_conj u t hz] at he
    have hSC (w : ℂ) : stieltjesVector (eigenvalue u) (conj w) = conj (stieltjesVector (eigenvalue u) w) := by
      simp only [stieltjesVector,map_mul,map_inv₀,map_natCast,map_sum,map_sub,Complex.conj_ofReal]
    rw [hSC] at he
    simpa only [Complex.conj_conj] using congrArg (fun w : ℂ => conj w) he
  · exact hUpper z h

/-- The exact reciprocal stability identity for the derivative of the
subordinate point. No bulk lower bound is required for this algebraic identity. -/
theorem deformedShiftSubordination_stability_mul_response {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) :
    (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z)*
      (1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z) = 1 := by
  let m := deformedFreeStieltjesComplex u t
  let w := deformedShiftSubordinatePoint u t
  let R := deformedShiftSubordinatePoleSquareMean u t z
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm : DifferentiableAt ℂ m z := differentiableAt_deformedFreeStieltjesComplex hn u ht hz
  have hw : HasDerivAt w (1+(t : ℂ)*deriv m z) z :=
    (hasDerivAt_id z).add (hm.hasDerivAt.const_mul _)
  have hM := (hasDerivAt_finiteStieltjes_of_ne (eigenvalue u)
    (deformedShiftSubordinatePoint_im_ne_zero hn u ht.le hz)).comp z hw
  have hEq : m =ᶠ[𝓝 z] stieltjesVector (eigenvalue u) ∘ w := by
    have hOpen : IsOpen {q : ℂ | q.im ≠ 0} :=
      Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
    filter_upwards [hOpen.mem_nhds hz] with q hq
    exact deformedFreeStieltjesComplex_eq_stieltjesVector hn u ht.le hq
  have hSlope : deriv m z = R*(1+(t : ℂ)*deriv m z) := by
    simpa only [R,deformedShiftSubordinatePoleSquareMean,deformedShiftSubordinatePole,
      w,Fintype.card_fin] using (hM.congr_of_eventuallyEq hEq).deriv
  change (1-(t : ℂ)*R)*(1+(t : ℂ)*deriv m z) = 1
  linear_combination ((t : ℂ)*hSlope)

/-- In either half-plane, differentiation of an individual pole inserts the
reciprocal stability factor of the actual physical branch. -/
theorem hasDerivAt_deformedShiftSubordinatePole {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) (j : Fin n) :
    HasDerivAt (fun q => deformedShiftSubordinatePole u t q j)
      ((deformedShiftSubordinatePole u t z j)^2/(1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z)) z := by
  let m := deformedFreeStieltjesComplex u t
  let w := deformedShiftSubordinatePoint u t
  let R := deformedShiftSubordinatePoleSquareMean u t z
  have hm : DifferentiableAt ℂ m z := differentiableAt_deformedFreeStieltjesComplex hn u ht hz
  have hw : HasDerivAt w (1+(t : ℂ)*deriv m z) z :=
    (hasDerivAt_id z).add (hm.hasDerivAt.const_mul _)
  have hNe : (eigenvalue u j : ℂ)-w z ≠ 0 := by
    intro h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht.le hz
      (by simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] using congrArg Complex.im h)
  have h := ((hw.const_sub (eigenvalue u j : ℂ)).inv hNe)
  have hS := deformedShiftSubordination_stability_mul_response hn u ht hz
  change (1-(t : ℂ)*R)*(1+(t : ℂ)*deriv m z) = 1 at hS
  have hResp : 1+(t : ℂ)*deriv m z = (1-(t : ℂ)*R)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hS)
  simp only [neg_neg,hResp] at h
  change HasDerivAt (fun q => ((eigenvalue u j : ℂ)-w q)⁻¹)
    (((eigenvalue u j : ℂ)-w z)⁻¹^2/(1-(t : ℂ)*R)) z
  convert h using 1; simp [div_eq_mul_inv,inv_pow,mul_comm]

end LevyProbe
