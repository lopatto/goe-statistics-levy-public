module

public import Gaussian.FreeCauchyPrimitive
public import Gaussian.SubordinatePoint
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The physical free-convolution branch on the two nonreal half-planes. -/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology BigOperators

namespace LevyProbe

/-- The scalar transform uses the upper-half-plane convention. The
physical lower-half-plane transform is the reflected upper branch. -/
def deformedFreeStieltjesComplex {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) : ℂ :=
  if z.im < 0 then conj (freeStieltjes u t z.re (-z.im)) else freeStieltjes u t z.re z.im

theorem deformedFreeStieltjesComplex_of_im_nonneg {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z : ℂ} (hz : 0 ≤ z.im) : deformedFreeStieltjesComplex u t z = freeStieltjes u t z.re z.im := by
  simp [deformedFreeStieltjesComplex,not_lt.mpr hz]

theorem deformedFreeStieltjesComplex_of_im_neg {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z : ℂ} (hz : z.im < 0) :
    deformedFreeStieltjesComplex u t z = conj (freeStieltjes u t z.re (-z.im)) := by
  simp [deformedFreeStieltjesComplex,hz]

theorem deformedFreeStieltjesComplex_conj_of_im_ne_zero {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    deformedFreeStieltjesComplex u t (conj z) = conj (deformedFreeStieltjesComplex u t z) := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : 0 ≤ (conj z).im := by simpa only [Complex.conj_im,neg_nonneg] using h.le
    rw [deformedFreeStieltjesComplex_of_im_neg u t h,deformedFreeStieltjesComplex_of_im_nonneg u t hc,
      Complex.conj_re,Complex.conj_im,Complex.conj_conj]
  · have hc : (conj z).im < 0 := by simpa only [Complex.conj_im,neg_lt_zero] using h
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t h.le,deformedFreeStieltjesComplex_of_im_neg u t hc,
      Complex.conj_re,Complex.conj_im,neg_neg]

theorem norm_deformedFreeStieltjesComplex_le_inv_abs_height {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedFreeStieltjesComplex u t z‖ ≤ |z.im|⁻¹ := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [deformedFreeStieltjesComplex_of_im_neg u t h,Complex.norm_conj,abs_of_neg h]
    exact freeStieltjes_norm_le_inv_height hn u ht (neg_pos.mpr h)
  · rw [deformedFreeStieltjesComplex_of_im_nonneg u t h.le,abs_of_pos h]
    exact freeStieltjes_norm_le_inv_height hn u ht h

/-- The derivative of the upper physical branch is the squared-pole response
multiplied by the inverse stability factor (1-tR_2). -/
theorem hasDerivAt_deformedFreeStieltjesComplex_upper {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let w := freeBranchPoint (eigenvalue u) ht z
    let R₂ := (n : ℂ)⁻¹*∑ j, (inversePole (eigenvalue u) w j)^2
    HasDerivAt (deformedFreeStieltjesComplex u t) (R₂/(1-(t : ℂ)*R₂)) z := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro w R₂
  let v := eigenvalue u
  have hW := hasDerivAt_freeBranchPoint v ht hz
  have hM := hasDerivAt_finiteStieltjes v (freeBranchPoint_im_pos v ht hz)
  have h : HasDerivAt (fun q => stieltjesVector v (freeBranchPoint v ht q))
      (R₂*(1-(t : ℂ)*R₂)⁻¹) z := by
    simpa only [w,R₂,v,Fintype.card_fin,Function.comp_def] using hM.comp z hW
  have hEq : deformedFreeStieltjesComplex u t =ᶠ[𝓝 z]
      fun q => stieltjesVector v (freeBranchPoint v ht q) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with q hq
    rw [deformedFreeStieltjesComplex_of_im_nonneg u t hq.le]
    simpa only [v,Complex.re_add_im] using (stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u (E := q.re) ht hq).symm
  simpa only [div_eq_mul_inv] using h.congr_of_eventuallyEq hEq

/-- The physical free convolution is holomorphic at every nonreal point. -/
theorem differentiableAt_deformedFreeStieltjesComplex {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (deformedFreeStieltjesComplex u t) z := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hpos : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
    have hD := (hasDerivAt_deformedFreeStieltjesComplex_upper hn u ht hpos).conj_conj
    rw [Complex.conj_conj] at hD
    have he : deformedFreeStieltjesComplex u t =ᶠ[𝓝 z] conj ∘ deformedFreeStieltjesComplex u t ∘ conj := by
      filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with q hq
      simp only [Function.comp_apply,deformedFreeStieltjesComplex_conj_of_im_ne_zero u t hq.ne,
        Complex.conj_conj]
    exact (hD.congr_of_eventuallyEq he).differentiableAt
  · exact (hasDerivAt_deformedFreeStieltjesComplex_upper hn u ht h).differentiableAt

end LevyProbe
