module

public import Gaussian.MatrixBrownianGrid
public import Gaussian.GOETraceNoise

/-! Exact predictable linear-observation covariance for one deterministic Brownian increment. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped ENNReal NNReal Matrix

namespace LevyProbe

private theorem orthogonalConjugation_one_apply {n : ℕ} (w : UpperEntries n) :
    orthogonalConjugation (1 : Matrix.orthogonalGroup (Fin n) ℝ) w = w := by
  funext q
  rw [orthogonalConjugation_apply]
  simp [symmetricFill, min_eq_left q.property, max_eq_right q.property]

/-- The actual real upper increment is a fresh scaled GOE independent of the full matrix past. -/
theorem hasLaw_matrixBrownian_past_and_realUpperIncrement {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) :
    let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let I (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    HasLaw (fun ω => (past ω, I ω))
      ((P.map past).prod ((goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w))) P := by
  simpa only [orthogonalConjugation_one_apply] using
    hasLaw_matrixBrownian_rotatedUpper hB hInd H₀ t₀ s
      (U := fun _ => (1 : Matrix.orthogonalGroup (Fin n) ℝ)) measurable_const

/-- A real symmetric test selected from the past pairs with one fresh matrix Brownian increment. -/
def matrixBrownianLinearIncrement {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0) (T : MatrixBrownianPast n t₀ → Herm ℝ n)
    (ω : Ω) : ℝ :=
  let past (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let I := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  inner ℝ (T past) (Herm.ofPair I)

/-- The predictable matrix linear observation has exact second moment
`(2s/n) E ‖T‖²` at each deterministic step. -/
theorem lintegral_matrixBrownianLinearIncrement_square {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {T : MatrixBrownianPast n t₀ → Herm ℝ n} (hT : Measurable T) :
    (∫⁻ ω, ENNReal.ofReal ((matrixBrownianLinearIncrement B H₀ t₀ s T ω)^2) ∂P) =
      ENNReal.ofReal (2*(s : ℝ) / (n : ℝ)) *
        ∫⁻ ω, ENNReal.ofReal (‖T (fun u : Iic t₀ => TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)‖^2) ∂P := by
  let X := MatrixBrownianPast n t₀
  let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let I (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let ν := (goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w)
  have hLaw : HasLaw (fun ω => (past ω, I ω)) ((P.map past).prod ν) P := by
    exact hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ t₀ s
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  let F (p : X × UpperEntries n) := ENNReal.ofReal ((inner ℝ (T p.1) (Herm.ofPair p.2))^2)
  let G (p : X) := ENNReal.ofReal (‖T p‖^2)
  have hf : Measurable F :=
    (((hT.comp measurable_fst).inner ((Herm.measurable_ofPair n).comp measurable_snd)).pow_const 2).ennreal_ofReal
  have hg : Measurable G := (hT.norm.pow_const 2).ennreal_ofReal
  change (∫⁻ ω, F (past ω, I ω) ∂P) = _ * ∫⁻ ω, G (past ω) ∂P
  rw [← lintegral_map' hf.aemeasurable hLaw.aemeasurable, hLaw.map_eq]
  exact (lintegral_scaled_goe_inner_square_prod (P.map past) hT s.2).trans
    (congrArg (ENNReal.ofReal (2*(s : ℝ) / (n : ℝ)) * ·) (lintegral_map' hg.aemeasurable hPast))

private theorem measurable_matrixBrownianLinearObservation {n : ℕ}
    {X : Type*} [MeasurableSpace X] {T : X → Herm ℝ n} (hT : Measurable T) :
    Measurable (fun p : X × UpperEntries n => inner ℝ (T p.1) (Herm.ofPair p.2)) :=
  (hT.comp measurable_fst).inner ((Herm.measurable_ofPair n).comp measurable_snd)

/-- A matrix linear observation of a fresh increment has mean zero for every predictable test. -/
theorem integral_matrixBrownianLinearIncrement_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {T : MatrixBrownianPast n t₀ → Herm ℝ n} (hT : Measurable T) :
    (∫ ω, matrixBrownianLinearIncrement B H₀ t₀ s T ω ∂P) = 0 := by
  let X := MatrixBrownianPast n t₀
  let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let I (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let F (p : X × UpperEntries n) := inner ℝ (T p.1) (Herm.ofPair p.2)
  have hLaw := hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ t₀ s
  have hf : Measurable F := measurable_matrixBrownianLinearObservation hT
  change (∫ ω, F (past ω, I ω) ∂P) = 0
  rw [← integral_map hLaw.aemeasurable hf.aestronglyMeasurable, hLaw.map_eq]
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  exact integral_scaled_goe_inner_prod_eq_zero (P.map past) s.2

/-- The same exact covariance is a real expectation whenever the predictable test has a finite
mean squared Hilbert–Schmidt norm. -/
theorem memLp_and_integral_matrixBrownianLinearIncrement_square {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {T : MatrixBrownianPast n t₀ → Herm ℝ n} (hT : Measurable T) :
    let past (ω : Ω) (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    Integrable (fun ω => ‖T (past ω)‖^2) P →
      MemLp (matrixBrownianLinearIncrement B H₀ t₀ s T) 2 P ∧
      (∫ ω, (matrixBrownianLinearIncrement B H₀ t₀ s T ω)^2 ∂P) =
        (2*(s : ℝ) / (n : ℝ)) * ∫ ω, ‖T (past ω)‖^2 ∂P := by
  intro past hInt
  let Y := matrixBrownianLinearIncrement B H₀ t₀ s T
  have hLaw := hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ t₀ s
  have hY : AEStronglyMeasurable Y P :=
    ((measurable_matrixBrownianLinearObservation hT).comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable
  have hYnn : 0 ≤ᵐ[P] (fun ω => Y ω ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have hTnn : 0 ≤ᵐ[P] (fun ω => ‖T (past ω)‖^2) := ae_of_all _ fun _ => sq_nonneg _
  have hExact := lintegral_matrixBrownianLinearIncrement_square hB hInd H₀ t₀ s hT
  change (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) =
    ENNReal.ofReal (2*(s : ℝ) / (n : ℝ)) * ∫⁻ ω, ENNReal.ofReal (‖T (past ω)‖^2) ∂P at hExact
  have hYSq : Integrable (fun ω => Y ω ^ 2) P := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hYnn).2 ?_⟩
    · exact (hY.aemeasurable.pow_const 2).aestronglyMeasurable
    · rw [hExact]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_ofReal hTnn).1 hInt.2)
  refine ⟨(memLp_two_iff_integrable_sq hY).2 hYSq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hYSq hYnn,
    ← ofReal_integral_eq_lintegral_ofReal hInt hTnn, ← ENNReal.ofReal_mul (by positivity)] at hExact
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hYnn) (mul_nonneg (by positivity) (integral_nonneg_of_ae hTnn))).1 hExact

end LevyProbe
