module

public import Local.Resolvent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The diagonal spectral resolvent as a holomorphic function of one complex parameter. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The usual diagonal spectral resolvent, with the spectral parameter kept complex. -/
def diagonalResolventComplex {n : ℕ} (x : UpperEntries n) (j : Fin n) (z : ℂ) : ℂ :=
  diagonalResolvent x j z.re z.im

theorem diagonalResolventComplex_eq_spectralSum {n : ℕ} (x : UpperEntries n) (j : Fin n)
    (z : ℂ) :
    diagonalResolventComplex x j z =
      ∑ k, (((symmetricFill_isHermitian x).eigenvectorBasis k j *
        (symmetricFill_isHermitian x).eigenvectorBasis k j : ℝ) : ℂ) /
          ((eigenvalue x k : ℂ)-z) := by
  unfold diagonalResolventComplex diagonalResolvent resolventEntry
  simp only [sub_sub,Complex.re_add_im]

theorem measurable_diagonalResolventComplex {n : ℕ} (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun x : UpperEntries n => diagonalResolventComplex x j z) :=
  (continuous_resolventEntry j j z.re z.im hz).measurable

theorem differentiableAt_diagonalResolventComplex {n : ℕ} (x : UpperEntries n) (j : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (diagonalResolventComplex x j) z := by
  simp only [show diagonalResolventComplex x j = _ from funext (diagonalResolventComplex_eq_spectralSum x j)]
  apply DifferentiableAt.fun_sum
  intro k _
  let a : ℂ := (((symmetricFill_isHermitian x).eigenvectorBasis k j *
    (symmetricFill_isHermitian x).eigenvectorBasis k j : ℝ) : ℂ)
  let pole : ℂ := (eigenvalue x k : ℂ)
  change DifferentiableAt ℂ (fun w : ℂ => a/(pole-w)) z
  have hA : DifferentiableAt ℂ (fun _ : ℂ => a) z := differentiableAt_const _
  have hD : DifferentiableAt ℂ (fun w : ℂ => pole-w) z :=
    (differentiableAt_const _).sub differentiableAt_id
  refine hA.div hD ?_
  intro h
  exact hz (neg_eq_zero.mp (by
    simpa only [pole,Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub] using congrArg Complex.im h))

theorem diagonalResolventComplex_conj {n : ℕ} (x : UpperEntries n) (j : Fin n) (z : ℂ) :
    diagonalResolventComplex x j (conj z) = conj (diagonalResolventComplex x j z) := by
  simp only [diagonalResolventComplex_eq_spectralSum,map_sum,map_div₀,map_sub,Complex.conj_ofReal]

theorem norm_diagonalResolventComplex_le_inv_of_im_pos {n : ℕ} (x : UpperEntries n)
    (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ‖diagonalResolventComplex x j z‖ ≤ z.im⁻¹ := by
  simpa only [diagonalResolventComplex,one_div] using norm_diagonalResolvent_le_inv x j z.re z.im hz

theorem norm_diagonalResolventComplex_sub_le_of_im_pos {n : ℕ} (x : UpperEntries n)
    (j : Fin n) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖diagonalResolventComplex x j z-diagonalResolventComplex x j w‖ ≤
      ‖z-w‖/(z.im*w.im) := by
  simpa only [diagonalResolventComplex,diagonalResolvent,Complex.re_add_im] using
    norm_resolventEntry_sub_le_spectral x j j z.re w.re z.im w.im hz hw

end LevyProbe
