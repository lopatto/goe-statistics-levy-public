module

public import Gaussian.MatrixBrownianQuadraticNoise

/-! Exact deterministic-grid fluctuation estimates for the centered Dyson drift coefficients. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- Centered quadratic observations from nonoverlapping deterministic increments have zero
cross expectation, with arbitrary measurable past-dependent frames and weights. -/
theorem integral_matrixBrownianWeightedSquareIncrement_mul_eq_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s d t e : ℝ≥0} (h : s+d ≤ t)
    {U : MatrixBrownianPast n s → Matrix.orthogonalGroup (Fin n) ℝ}
    {V : MatrixBrownianPast n t → Matrix.orthogonalGroup (Fin n) ℝ}
    (hU : Measurable U) (hV : Measurable V)
    {a : MatrixBrownianPast n s → UpperEntries n}
    {c : MatrixBrownianPast n t → UpperEntries n}
    (ha : Measurable a) (hc : Measurable c) :
    (∫ ω, matrixBrownianWeightedSquareIncrement B H₀ s d U a ω *
      matrixBrownianWeightedSquareIncrement B H₀ t e V c ω ∂P) = 0 := by
  let past (ω : Ω) (u : Iic t) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let S := matrixBrownianSegmentFromPast (n := n) h
  let F (p : MatrixBrownianPast n t) := weightedCenteredSquare (upperGOEVariance d) (a (S p).1)
    (orthogonalConjugation (U (S p).1) (S p).2)
  have hS : Measurable S := measurable_matrixBrownianSegmentFromPast h
  have hF : Measurable F := measurable_weightedCenteredSquare (upperGOEVariance d)
    (ha.comp hS.fst) ((measurable_stateConjugation hU).comp hS)
  have hMeas : Measurable (fun p => F p • c p) := hF.smul hc
  have hMean := (matrixBrownianWeightedSquareIncrement_moments hB hInd H₀ t e hV hMeas).2.1
  rw [← hMean]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hEq : matrixBrownianWeightedSquareIncrement B H₀ s d U a ω = F (past ω) := rfl
  rw [hEq]
  simp only [matrixBrownianWeightedSquareIncrement, weightedCenteredSquare_smul, past]

/-- The squared fluctuation on a deterministic grid is the sum of the exact conditional
second moments. Predictable indicator weights can stop the sum at any grid-detectable event. -/
theorem integral_sq_matrixBrownianWeightedSquareIncrement_grid {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    {U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ}
    {c : ∀ j, MatrixBrownianPast n (t j) → UpperEntries n}
    (hU : ∀ j, Measurable (U j)) (hc : ∀ j, Measurable (c j)) :
    let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let d (j : ℕ) := t (j+1) - t j
    let V (j : ℕ) (ω : Ω) :=
      ∑ q, 2 * (c j (past j ω) q)^2 * (upperGOEVariance (d j) q : ℝ)^2
    let Y (j : ℕ) := matrixBrownianWeightedSquareIncrement B H₀ (t j) (d j) (U j) (c j)
    (∀ j < m, Integrable (V j) P) →
    (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) =
      ∑ j ∈ Finset.range m, ∫ ω, V j ω ∂P := by
  intro past d V Y hInt
  have hL (j : ℕ) (hj : j < m) := memLp_and_integral_matrixBrownianWeightedSquareIncrement_square
    hB hInd H₀ (t j) (d j) (hU j) (hc j) (hInt j hj)
  have hCross (j k : ℕ) (hjk : j < k) (_hk : k < m) :
      (∫ ω, Y j ω * Y k ω ∂P) = 0 := by
    have hTime (j : ℕ) : t j + d j = t (j+1) :=
      add_tsub_cancel_of_le (ht (Nat.le_succ j))
    have hOrder : t j + d j ≤ t k := (hTime j).le.trans (ht hjk)
    exact integral_matrixBrownianWeightedSquareIncrement_mul_eq_zero
      hB hInd H₀ hOrder (hU j) (hU k) (hc j) (hc k)
  rw [integral_sq_finsetSum_of_uncorrelated (fun j hj => (hL j (Finset.mem_range.1 hj)).1) hCross]
  exact Finset.sum_congr rfl fun j hj => (hL j (Finset.mem_range.1 hj)).2

/-- Uniformly bounded predictable quadratic weights have mesh mean-square error of order
mesh size times elapsed time, at the exact real GOE variances. -/
theorem integral_sq_matrixBrownianWeightedSquareIncrement_grid_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (δ : ℝ≥0)
    (hMesh : ∀ j < m, t (j+1) - t j ≤ δ)
    {C : ℝ} (hC : 0 ≤ C)
    {U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ}
    {c : ∀ j, MatrixBrownianPast n (t j) → UpperEntries n}
    (hU : ∀ j, Measurable (U j)) (hc : ∀ j, Measurable (c j))
    (hBound : ∀ j < m, ∀ p q, |c j p q| ≤ C) :
    let d (j : ℕ) := t (j+1) - t j
    let Y (j : ℕ) := matrixBrownianWeightedSquareIncrement B H₀ (t j) (d j) (U j) (c j)
    (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) ≤
      (∑ q : UpperIndex n, 2 * C^2 * (upperGOEVariance 1 q : ℝ)^2) *
        (δ : ℝ) * ((t m : ℝ) - (t 0 : ℝ)) := by
  intro d Y
  let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let V (j : ℕ) (ω : Ω) :=
    ∑ q, 2 * (c j (past j ω) q)^2 * (upperGOEVariance (d j) q : ℝ)^2
  let K := ∑ q : UpperIndex n, 2 * C^2 * (upperGOEVariance 1 q : ℝ)^2
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  have hK : 0 ≤ K := by unfold K; positivity
  have hVnn (j : ℕ) (ω : Ω) : 0 ≤ V j ω := by unfold V; positivity
  have hV (j : ℕ) (hj : j < m) (ω : Ω) : V j ω ≤ K * (d j : ℝ)^2 := by
    have hVar (q : UpperIndex n) : (upperGOEVariance (d j) q : ℝ) =
        (d j : ℝ) * (upperGOEVariance 1 q : ℝ) := by
      simp only [coe_upperGOEVariance, NNReal.coe_one, one_mul]
    unfold V K
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [hVar, mul_pow]
    calc
      _ ≤ 2 * C^2 * ((d j : ℝ)^2 * (upperGOEVariance 1 q : ℝ)^2) := by
        have hSq := sq_le_sq₀ (abs_nonneg (c j (past j ω) q)) hC
        have h := hSq.2 (hBound j hj (past j ω) q)
        rw [sq_abs] at h
        gcongr
      _ = _ := by ring
  have hInt (j : ℕ) (hj : j < m) : Integrable (V j) P := by
    have hPast : AEMeasurable (past j) P :=
      measurable_fst.comp_aemeasurable
        (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t j) (d j)).aemeasurable
    have hFn : Measurable (fun p => ∑ q, 2 * (c j p q)^2 * (upperGOEVariance (d j) q : ℝ)^2) := by
      refine Finset.measurable_sum _ fun q _ => ?_
      exact ((((measurable_pi_apply q).comp (hc j)).pow_const 2).const_mul 2).mul_const _
    exact (integrable_const (K * (d j : ℝ)^2)).mono_nonneg
      (hFn.comp_aemeasurable hPast).aestronglyMeasurable
      (ae_of_all _ (hVnn j)) (ae_of_all _ (hV j hj))
  have hExact := integral_sq_matrixBrownianWeightedSquareIncrement_grid hB hInd H₀ t ht m hU hc hInt
  change (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) =
    ∑ j ∈ Finset.range m, ∫ ω, V j ω ∂P at hExact
  rw [hExact]
  have hdSum : (∑ j ∈ Finset.range m, (d j : ℝ)) = (t m : ℝ) - (t 0 : ℝ) := by
    rw [← NNReal.coe_sub (ht (Nat.zero_le m)), ← NNReal.coe_sum]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (Finset.sum_range_tsub ht m)
  calc
    _ ≤ ∑ j ∈ Finset.range m, K * (d j : ℝ)^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (hInt j (Finset.mem_range.1 hj)) (integrable_const (K * (d j : ℝ)^2))
          (hV j (Finset.mem_range.1 hj))
    _ ≤ ∑ j ∈ Finset.range m, K * (δ : ℝ) * (d j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hδ : (d j : ℝ) ≤ (δ : ℝ) := hMesh j (Finset.mem_range.1 hj)
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (d j).2) hK
    _ = _ := by rw [← Finset.mul_sum, hdSum]

end LevyProbe
