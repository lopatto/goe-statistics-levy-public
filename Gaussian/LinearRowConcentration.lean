module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! Conditional linear Gaussian errors from a fixed resolvent row. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A complex linear statistic of a real row. -/
def realRowLinearForm {J : Type*} [Fintype J] (a : J → ℂ) (x : J → ℝ) : ℂ :=
  ∑ j, a j*(x j : ℂ)

private theorem measureReal_realWeightedGaussianRow_le {J : Type*} [Fintype J]
    (a : J → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (Measure.pi fun _ : J => gaussianReal 0 1).real
      {x | 2*L*Real.sqrt (∑ j, (a j)^2) < |∑ j, a j*x j|} ≤ 2*Real.exp (-L^2) := by
  let μ := gaussianReal 0 1
  let P := Measure.pi fun _ : J => μ
  let F (x : J → ℝ) := ∑ j, a j*x j
  let C := ∑ j, (a j)^2
  let t := 2*L*Real.sqrt C
  have ht : 0 ≤ t := by unfold t; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  by_cases hc : 0 < C
  · let X (j : J) (x : J → ℝ) := x j
    let Y (j : J) (x : J → ℝ) := a j*x j
    let c (j : J) : ℝ≥0 := ⟨(a j)^2,sq_nonneg _⟩
    have hX : iIndepFun X P := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have hLaw (j : J) : HasLaw (X j) μ P := by
      have h : MeasurePreserving (X j) P μ := measurePreserving_eval _ j
      exact ⟨h.measurable.aemeasurable,h.map_eq⟩
    have hY : iIndepFun Y P :=
      hX.comp (fun j u => a j*u) (fun j => measurable_const.mul measurable_id)
    have hSub (j : J) : HasSubgaussianMGF (Y j) (c j) P := by
      have h : HasSubgaussianMGF (Y j) (c j*1) P :=
        ((hLaw j).hasSubgaussianMGF).const_mul (a j)
      rwa [mul_one] at h
    have hSum : HasSubgaussianMGF F (∑ j, c j) P :=
      HasSubgaussianMGF.sum_of_iIndepFun hY (fun j _ => hSub j)
    have hUpper := hSum.measure_ge_le ht
    have hLower := hSum.neg.measure_ge_le ht
    have hCoeff : (↑(∑ j, c j) : ℝ) = C := by
      rw [NNReal.coe_sum]
      rfl
    rw [hCoeff] at hUpper hLower
    have hEx : -t^2/(2*C) = -(2*L^2) := by
      unfold t
      rw [mul_pow,Real.sq_sqrt hC]
      field_simp [hc.ne']
    rw [hEx] at hUpper hLower
    have hS : {x | t < |F x|} ⊆ {x | t ≤ F x} ∪ {x | t ≤ -F x} := by
      intro x hx
      change t < |F x| at hx
      by_cases hz : 0 ≤ F x
      · exact Or.inl (le_of_lt (by simpa only [abs_of_nonneg hz] using hx))
      · exact Or.inr (le_of_lt (by simpa only [abs_of_neg (lt_of_not_ge hz)] using hx))
    refine (measureReal_mono hS).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add hUpper hLower).trans ?_
    have hE := Real.exp_le_exp.mpr (show -(2*L^2) ≤ -L^2 by nlinarith only [sq_nonneg L])
    linarith only [hE]
  · have hzero : ∀ j, a j = 0 := by
      intro j
      have h := Finset.single_le_sum (f := fun j => (a j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h' : (a j)^2 ≤ C := h
      nlinarith only [h',le_of_not_gt hc]
    have hEmpty : {x | t < |F x|} = (∅ : Set (J → ℝ)) := by
      ext x
      simp [F,hzero,not_lt_of_ge ht]
    change P.real {x | t < |F x|} ≤ _
    rw [hEmpty,measureReal_empty]
    positivity

/-- Uniform complex Gaussian linear concentration in the frozen coefficient vector. -/
theorem measureReal_gaussianRow_linear_deviation_le {J : Type*} [Fintype J]
    (a : J → ℂ) {L : ℝ} (hL : 0 ≤ L) :
    (Measure.pi fun _ : J => gaussianReal 0 1).real
      {x | 4*L*Real.sqrt (∑ j, ‖a j‖^2) < ‖realRowLinearForm a x‖} ≤ 4*Real.exp (-L^2) := by
  let P := Measure.pi fun _ : J => gaussianReal 0 1
  let F := realRowLinearForm a
  let B := Real.sqrt (∑ j, ‖a j‖^2)
  let S := {x | 2*L*Real.sqrt (∑ j, (a j).re^2) < |(F x).re|}
  let T := {x | 2*L*Real.sqrt (∑ j, (a j).im^2) < |(F x).im|}
  have hre (j : J) : (a j).re^2 ≤ ‖a j‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have him (j : J) : (a j).im^2 ≤ ‖a j‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _
  have hS : {x | 4*L*B < ‖F x‖} ⊆ S ∪ T := by
    intro x hx
    by_contra h
    have hRe : |(F x).re| ≤ 2*L*Real.sqrt (∑ j, (a j).re^2) :=
      le_of_not_gt (fun h' => h (Or.inl h'))
    have hIm : |(F x).im| ≤ 2*L*Real.sqrt (∑ j, (a j).im^2) :=
      le_of_not_gt (fun h' => h (Or.inr h'))
    have hRe' := hRe.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hre j)) (by positivity : 0 ≤ 2*L))
    have hIm' := hIm.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => him j)) (by positivity : 0 ≤ 2*L))
    have hNorm := (Complex.norm_le_abs_re_add_abs_im (F x)).trans (add_le_add hRe' hIm')
    exact (not_lt_of_ge (hNorm.trans_eq (by unfold B; ring))) hx
  have hRe (x : J → ℝ) : (F x).re = ∑ j, (a j).re*x j := by
    unfold F realRowLinearForm
    simp [Complex.re_sum,Complex.mul_re]
  have hIm (x : J → ℝ) : (F x).im = ∑ j, (a j).im*x j := by
    unfold F realRowLinearForm
    simp [Complex.im_sum,Complex.mul_im]
  have h₁ : P.real S ≤ 2*Real.exp (-L^2) := by
    unfold P S
    simpa only [hRe] using measureReal_realWeightedGaussianRow_le (fun j => (a j).re) hL
  have h₂ : P.real T ≤ 2*Real.exp (-L^2) := by
    unfold P T
    simpa only [hIm] using measureReal_realWeightedGaussianRow_le (fun j => (a j).im) hL
  exact (measureReal_mono hS).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))

end LevyProbe
