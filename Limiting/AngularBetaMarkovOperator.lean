module

public import Limiting.AngularBetaMinorization
public import Limiting.AngularWeightedGraph

/-! The beta Markov operator on continuous functions of the closed angular segment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

abbrev AngularContinuousFunctions := C(AngularSegment, ℂ)

/-- A continuous function on the segment, extended constantly past the endpoints. -/
def angularContinuousExtend (f : AngularContinuousFunctions) (x : ℝ) : ℂ := f (clampAngularSegment x)

theorem continuous_angularContinuousExtend (f : AngularContinuousFunctions) : Continuous (angularContinuousExtend f) :=
  f.continuous.comp continuous_clampAngularSegment

theorem integrable_angularContinuousExtend (f : AngularContinuousFunctions) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (angularContinuousExtend f) μ :=
  (integrable_const ‖f‖).mono' (continuous_angularContinuousExtend f).aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm (clampAngularSegment x))

theorem angularBetaTransition_angularContinuousExtend_eq_integral {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (f : AngularContinuousFunctions) (x : ℝ) :
    angularBetaTransition β (angularContinuousExtend f) x =
      ∫ u, angularContinuousExtend f u ∂angularBetaTransitionMeasure β x := by
  let μ := betaMeasure β β
  let ν := betaMeasure (1 - β) (2 * β)
  let d := angularContinuousExtend f
  let A (p : ℝ × ℝ) := angularBetaArgument x p.1 p.2
  let : IsProbabilityMeasure μ := isProbabilityMeasureBeta hβ hβ
  let : IsProbabilityMeasure ν := isProbabilityMeasureBeta (sub_pos.mpr hβ₁) (by positivity)
  have hM : Continuous A := by unfold A angularBetaArgument; fun_prop
  have hd : Continuous d := continuous_angularContinuousExtend f
  have hI : Integrable (d ∘ A) (μ.prod ν) :=
    (integrable_const ‖f‖).mono' (hd.comp hM).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  change (∫ v, ∫ l, d (angularBetaArgument x v l) ∂ν ∂μ) = ∫ u, d u ∂(μ.prod ν).map A
  rw [integral_map hM.measurable.aemeasurable hd.stronglyMeasurable.aestronglyMeasurable]
  change _ = ∫ p, (d ∘ A) p ∂μ.prod ν
  rw [integral_prod _ hI]
  rfl

/-- The normalized beta transition is a bounded linear operator on the continuous segment functions. -/
def angularBetaMarkovCLM {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    AngularContinuousFunctions →L[ℂ] AngularContinuousFunctions := by
  let T (f : AngularContinuousFunctions) : AngularContinuousFunctions :=
    ⟨fun x => angularBetaTransition β (angularContinuousExtend f) x,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_angularBetaTransition hβ hβ₁ (continuous_angularContinuousExtend f))⟩
  have hT (f : AngularContinuousFunctions) (x : AngularSegment) :
      T f x = ∫ u, angularContinuousExtend f u ∂angularBetaTransitionMeasure β x :=
    angularBetaTransition_angularContinuousExtend_eq_integral hβ hβ₁ f x
  let L : AngularContinuousFunctions →ₗ[ℂ] AngularContinuousFunctions :=
    { toFun := T
      map_add' := by
        intro f g
        ext x
        simp only [ContinuousMap.add_apply, hT]
        let μ := angularBetaTransitionMeasure β x
        let : IsProbabilityMeasure μ := isProbabilityMeasure_angularBetaTransitionMeasure hβ hβ₁ x
        change (∫ u, (angularContinuousExtend f u + angularContinuousExtend g u) ∂μ) = _
        rw [integral_add (integrable_angularContinuousExtend f μ) (integrable_angularContinuousExtend g μ)]
      map_smul' := by
        intro c f
        ext x
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, hT]
        change (∫ u, c • angularContinuousExtend f u ∂angularBetaTransitionMeasure β x) = _
        rw [integral_smul] }
  exact L.mkContinuous 1 fun f => by
    simp only [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x => ?_
    change ‖T f x‖ ≤ _
    rw [hT]
    let μ := angularBetaTransitionMeasure β x
    let : IsProbabilityMeasure μ := isProbabilityMeasure_angularBetaTransitionMeasure hβ hβ₁ x
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := angularContinuousExtend f)
      (ae_of_all _ fun y => f.norm_coe_le_norm (clampAngularSegment y))
    simpa using h

theorem angularBetaMarkovCLM_apply {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (f : AngularContinuousFunctions) (x : AngularSegment) :
    angularBetaMarkovCLM hβ hβ₁ f x = ∫ u, angularContinuousExtend f u ∂angularBetaTransitionMeasure β x :=
  angularBetaTransition_angularContinuousExtend_eq_integral hβ hβ₁ f x

theorem angularBetaMarkovCLM_const {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (c : ℂ) :
    angularBetaMarkovCLM hβ hβ₁ (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  ext x
  rw [angularBetaMarkovCLM_apply]
  let μ := angularBetaTransitionMeasure β x
  let : IsProbabilityMeasure μ := isProbabilityMeasure_angularBetaTransitionMeasure hβ hβ₁ x
  change (∫ _ : ℝ, c ∂μ) = c
  simp

/-- The average with respect to a fixed finite measure, output as a constant segment function. -/
def angularConstantAverageCLM (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AngularContinuousFunctions →L[ℂ] AngularContinuousFunctions := by
  let L : AngularContinuousFunctions →ₗ[ℂ] AngularContinuousFunctions :=
    { toFun := fun f => ContinuousMap.const _ (∫ u, angularContinuousExtend f u ∂μ)
      map_add' := by
        intro f g
        ext x
        change (∫ u, angularContinuousExtend f u + angularContinuousExtend g u ∂μ) =
          (∫ u, angularContinuousExtend f u ∂μ) + ∫ u, angularContinuousExtend g u ∂μ
        rw [integral_add (integrable_angularContinuousExtend f μ) (integrable_angularContinuousExtend g μ)]
      map_smul' := by
        intro c f
        ext x
        change (∫ u, c • angularContinuousExtend f u ∂μ) = c • ∫ u, angularContinuousExtend f u ∂μ
        rw [integral_smul] }
  refine L.mkContinuous (μ.real univ) fun f => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  change ‖∫ u, angularContinuousExtend f u ∂μ‖ ≤ _
  exact (norm_integral_le_of_norm_le_const (μ := μ) (f := angularContinuousExtend f)
    (ae_of_all _ fun y => f.norm_coe_le_norm (clampAngularSegment y))).trans_eq (mul_comm _ _)

theorem angularConstantAverageCLM_apply (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : AngularContinuousFunctions) (x : AngularSegment) :
    angularConstantAverageCLM μ f x = ∫ u, angularContinuousExtend f u ∂μ := rfl

theorem norm_angularConstantAverageCLM_le (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖angularConstantAverageCLM μ‖ ≤ μ.real univ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  rw [angularConstantAverageCLM_apply]
  exact (norm_integral_le_of_norm_le_const (μ := μ) (f := angularContinuousExtend f)
    (ae_of_all _ fun y => f.norm_coe_le_norm (clampAngularSegment y))).trans_eq (mul_comm _ _)

theorem angularConstantAverageCLM_const (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℂ) :
    angularConstantAverageCLM μ (ContinuousMap.const _ c) = ContinuousMap.const _ ((μ.real univ : ℂ) * c) := by
  ext x
  rw [angularConstantAverageCLM_apply]
  change (∫ _ : ℝ, c ∂μ) = _
  rw [integral_const, Complex.real_smul]
  rfl

end LevyProbe
