module

public import Gaussian.GOEQuadraticNoiseProduct
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

/-! Conditional moments of squared coordinates of a predictable Gaussian increment. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} {A B : Ω → ι → ℝ} {variance : ι → ℝ≥0}

/-- The independent Gaussian vector gives exact conditional moments for
arbitrary measurable past-dependent coordinate weights. -/
theorem weightedCenteredSquare_of_indepFun_moments
    (hA : AEMeasurable A P)
    (hB : HasLaw B (Measure.pi fun i => gaussianReal 0 (variance i)) P)
    (hInd : IndepFun A B P) :
    let Y (ω : Ω) := weightedCenteredSquare variance (A ω) (B ω)
    let V (ω : Ω) := ∑ i, 2*(A ω i)^2*(variance i:ℝ)^2
    AEMeasurable Y P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      (∫⁻ ω, ENNReal.ofReal ((Y ω)^2) ∂P) = ∫⁻ ω, ENNReal.ofReal (V ω) ∂P := by
  intro Y V
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let ν := Measure.pi fun i => gaussianReal 0 (variance i)
  let F (p : (ι → ℝ) × (ι → ℝ)) := weightedCenteredSquare variance p.1 p.2
  let H (x : ι → ℝ) := ∑ i, 2*(x i)^2*(variance i:ℝ)^2
  have hF : Measurable F := measurable_weightedCenteredSquare variance measurable_fst measurable_snd
  have hH : Measurable H := Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).pow_const 2).const_mul 2).mul_const _
  have hLaw : HasLaw (fun ω => (A ω,B ω)) ((P.map A).prod ν) P :=
    ⟨hA.prodMk hB.aemeasurable,(hInd.map_prod_eq_prod_map_map hA hB.aemeasurable).trans
      (congrArg (P.map A).prod hB.map_eq)⟩
  have hMom := weightedCenteredSquare_gaussianPi_prod_moments (P.map A) variance
    (c := id) measurable_id
  refine ⟨hF.comp_aemeasurable hLaw.aemeasurable,?_,?_⟩
  · exact (hLaw.integral_comp hF.aestronglyMeasurable).trans hMom.1
  · change (∫⁻ ω, ENNReal.ofReal ((F (A ω,B ω))^2) ∂P) = ∫⁻ ω, ENNReal.ofReal (H (A ω)) ∂P
    rw [← lintegral_map' ((hF.pow_const 2).ennreal_ofReal).aemeasurable hLaw.aemeasurable,hLaw.map_eq,
      ← lintegral_map' hH.ennreal_ofReal.aemeasurable hA]
    exact hMom.2

/-- A finite integrated variance recovers the real second moment and
square-integrability of the predictable centered quadratic increment. -/
theorem memLp_integral_sq_weightedCenteredSquare_of_indepFun
    (hA : AEMeasurable A P)
    (hB : HasLaw B (Measure.pi fun i => gaussianReal 0 (variance i)) P)
    (hInd : IndepFun A B P) :
    let Y (ω : Ω) := weightedCenteredSquare variance (A ω) (B ω)
    let V (ω : Ω) := ∑ i, 2*(A ω i)^2*(variance i:ℝ)^2
    Integrable V P → MemLp Y 2 P ∧ (∫ ω, (Y ω)^2 ∂P) = ∫ ω, V ω ∂P := by
  intro Y V hV
  obtain ⟨hY,_,hExact⟩ := weightedCenteredSquare_of_indepFun_moments hA hB hInd
  have hYnn : 0 ≤ᵐ[P] (fun ω => (Y ω)^2) := ae_of_all _ fun _ => sq_nonneg _
  have hVnn : 0 ≤ᵐ[P] V := ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => by positivity
  change (∫⁻ ω, ENNReal.ofReal ((Y ω)^2) ∂P) = ∫⁻ ω, ENNReal.ofReal (V ω) ∂P at hExact
  have hYSq : Integrable (fun ω => (Y ω)^2) P := by
    refine ⟨(hY.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hYnn).2 ?_⟩
    rw [hExact]
    exact (hasFiniteIntegral_iff_ofReal hVnn).1 hV.2
  refine ⟨(memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hYSq,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hYSq hYnn,← ofReal_integral_eq_lintegral_ofReal hV hVnn] at hExact
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hYnn) (integral_nonneg_of_ae hVnn)).1 hExact

end LevyProbe
