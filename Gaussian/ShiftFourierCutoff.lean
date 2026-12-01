module

public import Gaussian.ShiftFourier
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Fourier cutoff and shift substitution for LSY v4, (7.21) and (7.33). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

private theorem integrable_mul_of_norm_le_one {q g : ℝ → ℂ} (hq : Integrable q)
    (hgm : Measurable g) (hg : ∀ ξ, ‖g ξ‖ ≤ 1) :
    Integrable (fun ξ => q ξ * g ξ) := by
  refine hq.norm.mono' (hq.aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ξ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg ξ)

private theorem integrable_phase_mul {q : ℝ → ℂ} (hq : Integrable q) (s : ℝ) :
    Integrable (fun ξ => shiftFourierPhase ξ s * q ξ) := by
  have hP := continuous_shiftFourierPhase.comp
    (show Continuous (fun ξ : ℝ => (ξ, s)) by fun_prop)
  refine hq.norm.mono' (hP.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ξ => by simp only [norm_mul, norm_shiftFourierPhase, one_mul, le_rfl]

private theorem norm_shiftFourierEval_mul_sub_le_integral {q g h : ℝ → ℂ}
    (hq : Integrable q) (hgm : Measurable g) (hhm : Measurable h)
    (hg : ∀ ξ, ‖g ξ‖ ≤ 1) (hh : ∀ ξ, ‖h ξ‖ ≤ 1) (s : ℝ) :
    ‖shiftFourierEval (fun ξ => q ξ * g ξ) s - shiftFourierEval (fun ξ => q ξ * h ξ) s‖ ≤
      ∫ ξ, ‖q ξ‖ * ‖g ξ - h ξ‖ := by
  unfold shiftFourierEval
  rw [← integral_sub (integrable_phase_mul (integrable_mul_of_norm_le_one hq hgm hg) s)
    (integrable_phase_mul (integrable_mul_of_norm_le_one hq hhm hh) s)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ξ => ?_))
  change ‖shiftFourierPhase ξ s * (q ξ * g ξ) - shiftFourierPhase ξ s * (q ξ * h ξ)‖ = _
  rw [← mul_sub, ← mul_sub, norm_mul, norm_shiftFourierPhase, one_mul, norm_mul]

private theorem integrable_norm_mul_norm_sub_of_norm_le_one {q g h : ℝ → ℂ}
    (hq : Integrable q) (hgm : Measurable g) (hhm : Measurable h)
    (hg : ∀ ξ, ‖g ξ‖ ≤ 1) (hh : ∀ ξ, ‖h ξ‖ ≤ 1) :
    Integrable (fun ξ => ‖q ξ‖ * ‖g ξ - h ξ‖) := by
  refine (hq.norm.mul_const 2).mono' (hq.norm.aestronglyMeasurable.mul
    (hgm.sub hhm).norm.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith only [hg ξ, hh ξ])

/-- `universalityperturbation2`: a characteristic-function comparison on the support of a
Fourier amplitude suffices to substitute one independent shift for another. -/
theorem norm_shiftFourierEval_integral_shift_sub_le_of_charFun {q : ℝ → ℂ} (hq : Integrable q)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hChar : ∀ᵐ ξ ∂volume, q ξ = 0 ∨
      ‖charFun μ (2 * Real.pi * ξ) - charFun ν (2 * Real.pi * ξ)‖ ≤ ε) (s : ℝ) :
    ‖(∫ y, shiftFourierEval q (s + y) ∂μ) - ∫ y, shiftFourierEval q (s + y) ∂ν‖ ≤
      ε * ∫ ξ, ‖q ξ‖ := by
  let g (ξ : ℝ) := charFun μ (2 * Real.pi * ξ)
  let h (ξ : ℝ) := charFun ν (2 * Real.pi * ξ)
  have hgm : Measurable g := measurable_charFun.comp (by fun_prop)
  have hhm : Measurable h := measurable_charFun.comp (by fun_prop)
  have hg (ξ : ℝ) : ‖g ξ‖ ≤ 1 := norm_charFun_le_one _
  have hh (ξ : ℝ) : ‖h ξ‖ ≤ 1 := norm_charFun_le_one _
  rw [shiftFourierEval_integral_shift hq, shiftFourierEval_integral_shift hq]
  refine (norm_shiftFourierEval_mul_sub_le_integral hq hgm hhm hg hh s).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_norm_mul_norm_sub_of_norm_le_one hq hgm hhm hg hh)
    (hq.norm.const_mul ε) ?_
  filter_upwards [hChar] with ξ hξ
  rcases hξ with hzero | hSmall
  · simp [hzero]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hSmall (norm_nonneg _)

/-- `universalityperturbation2`: damping on a growing frequency window allows cutting to a
fixed band. Only the original amplitude's `L¹` tail is required beyond the window. -/
theorem norm_shiftFourierEval_cutoff_integral_shift_sub_le {q : ℝ → ℂ} (hq : Integrable q)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hRange : ∀ ξ, χ ξ ∈ Icc (0 : ℝ) 1) {σ A ε : ℝ} (hε : 0 ≤ ε)
    (hCut : ∀ ξ, |ξ| ≤ σ → χ ξ = 1)
    (hDamp : ∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun μ (2 * Real.pi * ξ)‖ ≤ ε)
    (s : ℝ) :
    ‖(∫ y, shiftFourierEval q (s + y) ∂μ) -
      ∫ y, shiftFourierEval (fun ξ => q ξ * (χ ξ : ℂ)) (s + y) ∂μ‖ ≤
      ε * (∫ ξ, ‖q ξ‖) + ∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖ := by
  let g (ξ : ℝ) := charFun μ (2 * Real.pi * ξ)
  let h (ξ : ℝ) := (χ ξ : ℂ) * g ξ
  let S := Icc (-A) A
  have hgm : Measurable g := measurable_charFun.comp (by fun_prop)
  have hχm : Measurable fun ξ => (χ ξ : ℂ) := Complex.continuous_ofReal.measurable.comp hχ
  have hhm : Measurable h := hχm.mul hgm
  have hχNorm (ξ : ℝ) : ‖(χ ξ : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hRange ξ).1] using (hRange ξ).2
  have hg (ξ : ℝ) : ‖g ξ‖ ≤ 1 := norm_charFun_le_one _
  have hh (ξ : ℝ) : ‖h ξ‖ ≤ 1 := by
    unfold h
    rw [norm_mul]
    exact mul_le_one₀ (hχNorm ξ) (norm_nonneg _) (hg ξ)
  have hDiff (ξ : ℝ) : ‖g ξ - h ξ‖ = (1 - χ ξ) * ‖g ξ‖ := by
    have hEq : g ξ - h ξ = (↑(1 - χ ξ) : ℂ) * g ξ := by
      unfold h
      simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hRange ξ).2)]
  have hOne (ξ : ℝ) : 1 - χ ξ ≤ 1 := by linarith only [(hRange ξ).1]
  have hD (ξ : ℝ) : ‖g ξ - h ξ‖ ≤ ‖g ξ‖ := by
    rw [hDiff]
    exact mul_le_of_le_one_left (norm_nonneg _) (hOne ξ)
  have hSmall (ξ : ℝ) (hS : ξ ∈ S) : ‖g ξ - h ξ‖ ≤ ε := by
    by_cases hσ : |ξ| ≤ σ
    · simpa only [hDiff, hCut ξ hσ, sub_self, zero_mul] using hε
    · exact (hD ξ).trans (hDamp ξ (lt_of_not_ge hσ) (abs_le.mpr hS))
  let J (ξ : ℝ) := ‖q ξ‖ * ‖g ξ - h ξ‖
  have hJ : Integrable J := integrable_norm_mul_norm_sub_of_norm_le_one hq hgm hhm hg hh
  have hInside : (∫ ξ in S, J ξ) ≤ ε * ∫ ξ, ‖q ξ‖ := by
    calc
      _ ≤ ∫ ξ in S, ε * ‖q ξ‖ := by
        refine setIntegral_mono_on hJ.integrableOn (hq.norm.const_mul ε).integrableOn
          measurableSet_Icc (fun ξ hS => ?_)
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hSmall ξ hS) (norm_nonneg _)
      _ ≤ ∫ ξ, ε * ‖q ξ‖ := setIntegral_le_integral (hq.norm.const_mul ε)
        (ae_of_all _ fun ξ => mul_nonneg hε (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hOutside : (∫ ξ in Sᶜ, J ξ) ≤ ∫ ξ in Sᶜ, ‖q ξ‖ := by
    refine setIntegral_mono_on hJ.integrableOn hq.norm.integrableOn measurableSet_Icc.compl
      (fun ξ _ => ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) ((hD ξ).trans (hg ξ))
  rw [shiftFourierEval_integral_shift hq,
    shiftFourierEval_integral_shift (integrable_mul_of_norm_le_one hq hχm hχNorm)]
  have hEq : (fun ξ => q ξ * (χ ξ : ℂ) * g ξ) = fun ξ => q ξ * h ξ := by
    funext ξ
    exact mul_assoc _ _ _
  rw [hEq]
  refine (norm_shiftFourierEval_mul_sub_le_integral hq hgm hhm hg hh s).trans ?_
  change (∫ ξ, J ξ) ≤ _
  rw [← integral_add_compl (show MeasurableSet S from measurableSet_Icc) hJ]
  exact add_le_add hInside hOutside

end LevyProbe
