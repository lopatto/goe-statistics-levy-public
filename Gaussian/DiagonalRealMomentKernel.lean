module

public import Gaussian.DiagonalResolventComplex
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! A holomorphic extension of four times the square of the real diagonal
resolvent at imaginary spectral parameters. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate NNReal

namespace LevyProbe

def diagonalImaginaryResolventPair {n : ℕ} (x : UpperEntries n) (j : Fin n) (w : ℂ) : ℂ :=
  diagonalResolventComplex x j (Complex.I*w) +
    conj (diagonalResolventComplex x j (Complex.I*conj w))

/-- The squared resolvent pair equals four times the real diagonal square on
the positive real axis, and is holomorphic as the height becomes complex. -/
def diagonalRealMomentKernel {n : ℕ} (x : UpperEntries n) (j : Fin n) (w : ℂ) : ℂ :=
  (diagonalImaginaryResolventPair x j w)^2

private theorem im_I_mul (w : ℂ) : (Complex.I*w).im = w.re := by
  simp [Complex.mul_im]

private theorem im_I_mul_conj (w : ℂ) : (Complex.I*conj w).im = w.re := by
  simp

theorem diagonalImaginaryResolventPair_eq {n : ℕ} (x : UpperEntries n) (j : Fin n) (w : ℂ) :
    diagonalImaginaryResolventPair x j w =
      diagonalResolventComplex x j (Complex.I*w) +
        diagonalResolventComplex x j (-Complex.I*w) := by
  unfold diagonalImaginaryResolventPair
  rw [← diagonalResolventComplex_conj]
  simp

theorem measurable_diagonalRealMomentKernel {n : ℕ} (j : Fin n) {w : ℂ}
    (hw : 0 < w.re) : Measurable (fun x : UpperEntries n => diagonalRealMomentKernel x j w) := by
  unfold diagonalRealMomentKernel diagonalImaginaryResolventPair
  have h₁ := measurable_diagonalResolventComplex j (z := Complex.I*w)
    (by rw [im_I_mul]; exact hw.ne')
  have h₂ := measurable_diagonalResolventComplex j (z := Complex.I*conj w)
    (by rw [im_I_mul_conj]; exact hw.ne')
  exact (h₁.add (Complex.continuous_conj.measurable.comp h₂)).pow_const 2

theorem differentiableOn_diagonalRealMomentKernel {n : ℕ} (x : UpperEntries n) (j : Fin n) :
    DifferentiableOn ℂ (diagonalRealMomentKernel x j) {w | 0 < w.re} := by
  intro w hw
  have hpos : 0 < w.re := hw
  have h₁ := differentiableAt_diagonalResolventComplex x j (z := Complex.I*w)
    (by rw [im_I_mul]; exact hpos.ne')
  have h₂ := differentiableAt_diagonalResolventComplex x j (z := -Complex.I*w)
    (by rw [neg_mul,Complex.neg_im,im_I_mul]; exact neg_ne_zero.mpr hpos.ne')
  have hp := h₁.comp w ((differentiableAt_const _).mul differentiableAt_id :
    DifferentiableAt ℂ (fun v : ℂ => Complex.I*v) w)
  have hm := h₂.comp w ((differentiableAt_const _).mul differentiableAt_id :
    DifferentiableAt ℂ (fun v : ℂ => -Complex.I*v) w)
  have hEq : diagonalRealMomentKernel x j = fun v =>
      (diagonalResolventComplex x j (Complex.I*v)+diagonalResolventComplex x j (-Complex.I*v))^2 := by
    funext v
    rw [diagonalRealMomentKernel,diagonalImaginaryResolventPair_eq]
  rw [hEq]
  exact ((hp.add hm).pow 2).differentiableWithinAt

theorem diagonalRealMomentKernel_at_real {n : ℕ} (x : UpperEntries n) (j : Fin n) (η : ℝ) :
    diagonalRealMomentKernel x j (η:ℂ) = ((4*(diagonalResolvent x j 0 η).re^2 : ℝ):ℂ) := by
  have hZ : diagonalResolventComplex x j (Complex.I*(η:ℂ)) = diagonalResolvent x j 0 η := by
    simp [diagonalResolventComplex,Complex.mul_re,Complex.mul_im]
  let R := diagonalResolvent x j 0 η
  have hR : R+conj R = ((2*R.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,two_mul]
  unfold diagonalRealMomentKernel diagonalImaginaryResolventPair
  rw [Complex.conj_ofReal,hZ,hR,← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (by ring)

private theorem norm_diagonalImaginaryResolventPair_le {n : ℕ} (x : UpperEntries n)
    (j : Fin n) {w : ℂ} {b : ℝ} (hb : 0 < b) (hw : b ≤ w.re) :
    ‖diagonalImaginaryResolventPair x j w‖ ≤ 2/b := by
  have hpos := hb.trans_le hw
  have h₁ := norm_diagonalResolventComplex_le_inv_of_im_pos x j
    (z := Complex.I*w) (by simpa only [im_I_mul] using hpos)
  have h₂ := norm_diagonalResolventComplex_le_inv_of_im_pos x j
    (z := Complex.I*conj w) (by simpa only [im_I_mul_conj] using hpos)
  have hinv := inv_anti₀ hb hw
  unfold diagonalImaginaryResolventPair
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  rw [im_I_mul] at h₁
  rw [im_I_mul_conj] at h₂
  exact (add_le_add (h₁.trans hinv) (h₂.trans hinv)).trans_eq (by ring)

private theorem norm_diagonalImaginaryResolventPair_sub_le {n : ℕ} (x : UpperEntries n)
    (j : Fin n) {w v : ℂ} {b : ℝ} (hb : 0 < b) (hw : b ≤ w.re) (hv : b ≤ v.re) :
    ‖diagonalImaginaryResolventPair x j w-diagonalImaginaryResolventPair x j v‖ ≤
      2*(‖w-v‖/(b*b)) := by
  have h₁ := norm_diagonalResolventComplex_sub_le_of_im_pos x j
    (z := Complex.I*w) (w := Complex.I*v)
    (by simpa only [im_I_mul] using hb.trans_le hw)
    (by simpa only [im_I_mul] using hb.trans_le hv)
  have h₂ := norm_diagonalResolventComplex_sub_le_of_im_pos x j
    (z := Complex.I*conj w) (w := Complex.I*conj v)
    (by simpa only [im_I_mul_conj] using hb.trans_le hw)
    (by simpa only [im_I_mul_conj] using hb.trans_le hv)
  rw [im_I_mul,im_I_mul,← mul_sub,norm_mul,Complex.norm_I,one_mul] at h₁
  rw [im_I_mul_conj,im_I_mul_conj,← mul_sub,norm_mul,Complex.norm_I,one_mul,
    ← map_sub,Complex.norm_conj] at h₂
  have hscale : ‖w-v‖/(w.re*v.re) ≤ ‖w-v‖/(b*b) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hb hb)
      (mul_le_mul hw hv hb.le (hb.le.trans hw))
  unfold diagonalImaginaryResolventPair
  rw [add_sub_add_comm,← map_sub]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact (add_le_add (h₁.trans hscale) (h₂.trans hscale)).trans_eq (by ring)

/-- Bounds uniform in matrix size and data control the squared kernel on every
closed right half-plane strictly separated from zero. -/
theorem diagonalRealMomentKernel_control {n : ℕ} (x : UpperEntries n) (j : Fin n)
    {b : ℝ} (hb : 0 < b) :
    (∀ w : ℂ, b ≤ w.re → ‖diagonalRealMomentKernel x j w‖ ≤ (2/b)^2) ∧
      LipschitzOnWith (Real.toNNReal (8/b^3)) (diagonalRealMomentKernel x j) {w | b ≤ w.re} := by
  constructor
  · intro w hw
    rw [diagonalRealMomentKernel,norm_pow]
    gcongr
    exact norm_diagonalImaginaryResolventPair_le x j hb hw
  · apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm,dist_eq_norm]
    let A := diagonalImaginaryResolventPair x j w
    let B := diagonalImaginaryResolventPair x j v
    change ‖A^2-B^2‖ ≤ 8/b^3*‖w-v‖
    rw [show A^2-B^2 = (A-B)*(A+B) by ring,norm_mul]
    calc
      _ ≤ (2*(‖w-v‖/(b*b)))*(2/b+2/b) := by
        exact mul_le_mul (norm_diagonalImaginaryResolventPair_sub_le x j hb hw hv)
          ((norm_add_le A B).trans (add_le_add
            (norm_diagonalImaginaryResolventPair_le x j hb hw)
            (norm_diagonalImaginaryResolventPair_le x j hb hv)))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

end LevyProbe
