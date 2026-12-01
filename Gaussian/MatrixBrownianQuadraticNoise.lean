module

public import Gaussian.GOEQuadraticNoiseProduct
public import Gaussian.MatrixBrownianGridIsometry

/-! Predictable centered quadratic perturbations of the actual real matrix Brownian increment. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The diagonal and off-diagonal variances of one time-scaled GOE increment. -/
def upperGOEVariance {n : ℕ} (s : ℝ≥0) (q : UpperIndex n) : NNReal :=
  ((s : ℝ) * ((if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ))).toNNReal

theorem coe_upperGOEVariance {n : ℕ} (s : ℝ≥0) (q : UpperIndex n) :
    (upperGOEVariance s q : ℝ) =
      (s : ℝ) * ((if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ)) := by
  unfold upperGOEVariance
  exact Real.coe_toNNReal _ (by positivity)

/-- One centered quadratic observation in a predictable orthogonal frame. The weights can depend
on the entire path through the left endpoint. -/
def matrixBrownianWeightedSquareIncrement {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0)
    (U : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ)
    (c : MatrixBrownianPast n t₀ → UpperEntries n) (ω : Ω) : ℝ :=
  let past (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let I := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  weightedCenteredSquare (upperGOEVariance s) (c past) (orthogonalConjugation (U past) I)

/-- Exact first and nonnegative second moments of a predictable weighted observation of centered
squares, for the true matrix Brownian increment. -/
theorem matrixBrownianWeightedSquareIncrement_moments {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {U : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ}
    (hU : Measurable U) {c : MatrixBrownianPast n t₀ → UpperEntries n} (hc : Measurable c) :
    let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let Y := matrixBrownianWeightedSquareIncrement B H₀ t₀ s U c
    AEMeasurable Y P ∧ (∫ ω, Y ω ∂P) = 0 ∧
    (∫⁻ ω, ENNReal.ofReal ((Y ω)^2) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (∑ q, 2 * (c (past ω) q)^2 * (upperGOEVariance s q : ℝ)^2) ∂P := by
  intro past Y
  let v := upperGOEVariance (n := n) s
  let ν := Measure.pi fun q : UpperIndex n => gaussianReal 0 (v q)
  let I (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let A (ω : Ω) := (past ω, orthogonalConjugation (U (past ω)) (I ω))
  let F (p : MatrixBrownianPast n t₀ × UpperEntries n) := weightedCenteredSquare v (c p.1) p.2
  let V (x : MatrixBrownianPast n t₀) := ∑ q, 2 * (c x q)^2 * (v q : ℝ)^2
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  have hLaw : HasLaw A ((P.map past).prod ν) P := by
    have h : HasLaw A
        ((P.map past).prod ((goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w))) P :=
      hasLaw_matrixBrownian_rotatedUpper hB hInd H₀ t₀ s hU
    have hν : (goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w) = ν :=
      map_scaled_goe_eq_pi (n := n) (s := (s : ℝ)) s.2
    rw [← hν]
    exact h
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hf : Measurable F := measurable_weightedCenteredSquare v (hc.comp measurable_fst) measurable_snd
  have hV : Measurable V := by
    unfold V
    refine Finset.measurable_sum _ fun q _ => ?_
    exact ((((measurable_pi_apply q).comp hc).pow_const 2).const_mul 2).mul_const _
  have hMoments := weightedCenteredSquare_gaussianPi_prod_moments (P.map past) v hc
  refine ⟨hf.comp_aemeasurable hLaw.aemeasurable, ?_, ?_⟩
  · change (∫ ω, F (A ω) ∂P) = 0
    rw [← integral_map hLaw.aemeasurable hf.aestronglyMeasurable, hLaw.map_eq]
    exact hMoments.1
  · change (∫⁻ ω, ENNReal.ofReal ((F (A ω))^2) ∂P) = ∫⁻ ω, ENNReal.ofReal (V (past ω)) ∂P
    rw [← lintegral_map' ((hf.pow_const 2).ennreal_ofReal).aemeasurable hLaw.aemeasurable,
      hLaw.map_eq, ← lintegral_map' hV.ennreal_ofReal.aemeasurable hPast]
    exact hMoments.2

/-- Integrable squared weight bounds give a real second moment for the centered quadratic
observation on one deterministic interval. -/
theorem memLp_and_integral_matrixBrownianWeightedSquareIncrement_square
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {U : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ}
    (hU : Measurable U) {c : MatrixBrownianPast n t₀ → UpperEntries n} (hc : Measurable c) :
    let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let Y := matrixBrownianWeightedSquareIncrement B H₀ t₀ s U c
    let V (ω : Ω) := ∑ q, 2 * (c (past ω) q)^2 * (upperGOEVariance s q : ℝ)^2
    Integrable V P → MemLp Y 2 P ∧ (∫ ω, (Y ω)^2 ∂P) = ∫ ω, V ω ∂P := by
  intro past Y V hV
  obtain ⟨hY, _, hExact⟩ := matrixBrownianWeightedSquareIncrement_moments hB hInd H₀ t₀ s hU hc
  have hYnn : 0 ≤ᵐ[P] (fun ω => Y ω ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have hVnn : 0 ≤ᵐ[P] V := ae_of_all _ fun ω => Finset.sum_nonneg
    (fun q _ => mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  change (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) = ∫⁻ ω, ENNReal.ofReal (V ω) ∂P at hExact
  have hYSq : Integrable (fun ω => Y ω ^ 2) P := by
    refine ⟨(hY.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hYnn).2 ?_⟩
    rw [hExact]
    exact (hasFiniteIntegral_iff_ofReal hVnn).1 hV.2
  refine ⟨(memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hYSq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hYSq hYnn,
    ← ofReal_integral_eq_lintegral_ofReal hV hVnn] at hExact
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hYnn) (integral_nonneg_of_ae hVnn)).1 hExact

end LevyProbe
