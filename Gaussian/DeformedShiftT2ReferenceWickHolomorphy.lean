module
public import Gaussian.DeformedShiftT2ReferenceWick
public import Gaussian.DeformedShiftVarianceContourAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The filled Wick reference kernel is jointly holomorphic on the product
of the two nonreal domains, including coincident spectral parameters. -/
theorem differentiableOn_deformedShiftT2ReferenceWick
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (_hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) (ψ : ℂ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2ReferenceWick u t p.1 p.2 ψ)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0} := by
  let S : Set ℂ := {z | z.im ≠ 0}
  let U : Set (ℂ × ℂ) := S ×ˢ S
  change DifferentiableOn ℂ _ U
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hO : IsOpen U := hS.prod hS
  let m := deformedFreeStieltjesComplex u t
  let A (i : Fin n) (z : ℂ) := z - (symmetricFill u i i : ℂ) + (t : ℂ) * m z
  let Q (z : ℂ) := 1 - (t : ℂ) * deformedShiftSubordinatePoleSquareMean u t z
  have hm : AnalyticOnNhd ℂ m S := by
    have h : DifferentiableOn ℂ m S := fun _ hz =>
      (differentiableAt_deformedFreeStieltjesComplex hn u ht hz).differentiableWithinAt
    exact h.analyticOnNhd hS
  have hA (i : Fin n) : AnalyticOnNhd ℂ (A i) S :=
    (analyticOnNhd_id.sub analyticOnNhd_const).add (analyticOnNhd_const.mul hm)
  have hANe (i : Fin n) (z : ℂ) (hz : z ∈ S) : A i z ≠ 0 := by
    intro h
    have he : A i z = deformedShiftSubordinatePoint u t z - (symmetricFill u i i : ℂ) := by
      unfold A deformedShiftSubordinatePoint m
      ring
    rw [he] at h
    exact deformedShiftSubordinatePoint_im_ne_zero hn u ht.le hz (by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] using
        congrArg Complex.im h)
  have hInv (i : Fin n) : AnalyticOnNhd ℂ (fun z => (A i z)⁻¹) S :=
    (hA i).inv (hANe i)
  have hpole (i : Fin n) :
      AnalyticOnNhd ℂ (fun z => deformedShiftSubordinatePole u t z i) S := by
    have h : DifferentiableOn ℂ (fun z => deformedShiftSubordinatePole u t z i) S :=
      fun _ hz =>
        (hasDerivAt_deformedShiftSubordinatePole hn u ht hz i).differentiableAt.differentiableWithinAt
    exact h.analyticOnNhd hS
  have hSq : AnalyticOnNhd ℂ (deformedShiftSubordinatePoleSquareMean u t) S := by
    unfold deformedShiftSubordinatePoleSquareMean
    apply analyticOnNhd_const.mul
    apply Finset.analyticOnNhd_fun_sum
    intro i _
    exact (hpole i).pow 2
  have hQ : AnalyticOnNhd ℂ Q S :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul hSq)
  have hQNe (z : ℂ) (hz : z ∈ S) : Q z ≠ 0 := by
    intro h
    have he := deformedShiftSubordination_stability_mul_response hn u ht hz
    change Q z * (1 + (t : ℂ) * deriv m z) = 1 at he
    rw [h, zero_mul] at he
    exact zero_ne_one he
  have hDf := analyticOnNhd_deformedShiftFreeDividedDifference hn u ht
  have hDq := analyticOnNhd_deriv_prod_second hO hDf
  have hFst : MapsTo Prod.fst U S := fun _ hp => hp.1
  have hSnd : MapsTo Prod.snd U S := fun _ hp => hp.2
  have hx (i : Fin n) := (hInv i).comp analyticOnNhd_fst hFst
  have hy (i : Fin n) := (hInv i).comp analyticOnNhd_snd hSnd
  have hQx := hQ.comp analyticOnNhd_fst hFst
  have hmQ := hm.deriv.comp analyticOnNhd_snd hSnd
  unfold deformedShiftT2ReferenceWick
  apply AnalyticOnNhd.differentiableOn
  apply AnalyticOnNhd.mul _ analyticOnNhd_const
  apply analyticOnNhd_const.mul
  apply Finset.analyticOnNhd_fun_sum
  intro i _
  exact (((hx i).pow 2).div hQx (fun p hp => hQNe p.1 hp.1)).mul
    (((hy i).neg.mul (analyticOnNhd_const.mul hDq)).add
      ((((hy i).pow 2).mul (analyticOnNhd_const.add (analyticOnNhd_const.mul hmQ))).mul
        ((analyticOnNhd_const.mul hDf).add analyticOnNhd_const)))

end LevyProbe
