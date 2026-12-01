module

public import Limiting.AngularBetaMarkovOperator
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Sub

/-! A rank-one decomposition gives the inverse of identity plus the beta Markov operator. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

set_option backward.isDefEq.respectTransparency false in
/-- The angular averaging plus identity is invertible on ordinary continuous profiles. -/
theorem isUnit_one_add_angularBetaMarkovCLM {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    IsUnit (1 + angularBetaMarkovCLM hβ hβ₁) := by
  obtain ⟨ε, hε, hε₁, hCommon⟩ := exists_angularBetaTransition_minorization hβ hβ₁
  let ν := volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))
  let μ₀ : Measure ℝ := ε • ν
  let : IsFiniteMeasure μ₀ := Measure.smul_finite ν (ne_top_of_lt (hε₁.trans ENNReal.one_lt_top))
  let e := μ₀.real univ
  have he : e = ε.toReal * (1 / 2 : ℝ) := by
    change (μ₀ univ).toReal = _
    unfold μ₀ ν
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.toReal_mul, Real.volume_Ioo]
    norm_num
  have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' (ne_top_of_lt (hε₁.trans ENNReal.one_lt_top))
  have hεR₁ : ε.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt (hε₁.trans ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr hε₁
  have he₀ : 0 < e := by linarith
  have he₁ : e < 1 := by linarith
  let T := angularBetaMarkovCLM hβ hβ₁
  let P := angularConstantAverageCLM μ₀
  let R := T - P
  have hRnorm : ‖R‖ ≤ 1 - e := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr he₁.le) fun f => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr he₁.le) (norm_nonneg _))).2 fun x => ?_
    let μ := angularBetaTransitionMeasure β x
    let : IsProbabilityMeasure μ := isProbabilityMeasure_angularBetaTransitionMeasure hβ hβ₁ x
    have hle : μ₀ ≤ μ := hCommon x x.property
    let : IsFiniteMeasure (μ - μ₀) := isFiniteMeasure_of_le μ Measure.sub_le
    have hMass : (μ - μ₀).real univ = 1 - e := by
      change ((μ - μ₀) univ).toReal = _
      rw [Measure.sub_apply MeasurableSet.univ hle, ENNReal.toReal_sub_of_le (hle _) (measure_ne_top _ _),
        measure_univ, ENNReal.toReal_one]
      rfl
    have hSum : (∫ u, angularContinuousExtend f u ∂μ) =
        (∫ u, angularContinuousExtend f u ∂(μ - μ₀)) + (∫ u, angularContinuousExtend f u ∂μ₀) := by
      rw [← integral_add_measure (integrable_angularContinuousExtend f (μ - μ₀))
        (integrable_angularContinuousExtend f μ₀), Measure.sub_add_cancel_of_le hle]
    change ‖(T f - P f) x‖ ≤ _
    rw [ContinuousMap.sub_apply, angularBetaMarkovCLM_apply, angularConstantAverageCLM_apply]
    change ‖(∫ u, angularContinuousExtend f u ∂μ) - ∫ u, angularContinuousExtend f u ∂μ₀‖ ≤ _
    rw [hSum, add_sub_cancel_right]
    have h := norm_integral_le_of_norm_le_const (μ := μ - μ₀) (f := angularContinuousExtend f)
      (ae_of_all _ fun y => f.norm_coe_le_norm (clampAngularSegment y))
    rw [hMass] at h
    exact h.trans_eq (mul_comm _ _)
  have hPnorm : ‖P‖ ≤ e := norm_angularConstantAverageCLM_le μ₀
  have hNeg (A : AngularContinuousFunctions →L[ℂ] AngularContinuousFunctions) :
      1 - -A = 1 + A := by
    apply ContinuousLinearMap.ext
    intro f
    rw [sub_apply, neg_apply, add_apply]
    exact sub_neg_eq_add _ _
  have hUnitR : IsUnit (1 + R) := by
    have h : ‖-R‖ < 1 := by rw [opNorm_neg]; linarith
    have hQ : IsUnit (1 - -R) := isUnit_one_sub_of_norm_lt_one (x := -R) h
    exact hNeg _ ▸ hQ
  let c := (2 - e)⁻¹
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hUnitP : IsUnit (1 + (c : ℂ) • P) := by
    have hBound : ‖-((c : ℂ) • P)‖ < 1 := by
      rw [opNorm_neg]
      have h := opNorm_smul_le (c : ℂ) P
      rw [Complex.norm_of_nonneg hc.le] at h
      refine h.trans_lt ((mul_le_mul_of_nonneg_left hPnorm hc.le).trans_lt ?_)
      unfold c
      rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    have hQ : IsUnit (1 - -((c : ℂ) • P)) :=
      isUnit_one_sub_of_norm_lt_one (x := -((c : ℂ) • P)) hBound
    exact hNeg _ ▸ hQ
  have hRP (f : AngularContinuousFunctions) : R (P f) = (((1 - e : ℝ)) : ℂ) • P f := by
    let k := ∫ u, angularContinuousExtend f u ∂μ₀
    have hP : P f = ContinuousMap.const _ k := rfl
    unfold R
    rw [hP, sub_apply, angularBetaMarkovCLM_const, angularConstantAverageCLM_const]
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change k - (e : ℂ) * k = (((1 - e : ℝ)) : ℂ) * k
    push_cast
    ring
  have hFactor : (1 + R) * ((c : ℂ) • P) = P := by
    apply ContinuousLinearMap.ext
    intro f
    rw [mul_apply_eq_comp, smul_apply, map_smul, add_apply, one_apply_eq_self, hRP]
    have hC : (c : ℂ) * (1 + (((1 - e : ℝ)) : ℂ)) = 1 := by
      have hReal : c * (1 + (1 - e)) = 1 := by
        unfold c
        rw [show (1 : ℝ) + (1 - e) = 2 - e by ring, inv_mul_cancel₀ (by linarith)]
      exact_mod_cast hReal
    calc
      _ = ((c : ℂ) * (1 + (((1 - e : ℝ)) : ℂ))) • P f := by
        rw [mul_smul]
        congr 1
        simpa only [one_smul] using (add_smul (1 : ℂ) (((1 - e : ℝ)) : ℂ) (P f)).symm
      _ = _ := by rw [hC, one_smul]
  have hEq : (1 + R) * (1 + (c : ℂ) • P) = 1 + T := by
    rw [mul_add, mul_one, hFactor]
    unfold R
    abel
  rw [← hEq]
  exact hUnitR.mul hUnitP

end LevyProbe
