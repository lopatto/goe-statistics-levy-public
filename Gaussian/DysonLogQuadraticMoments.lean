module

public import Gaussian.DysonLogDiagonalGrid

/-! Grid moments for the bounded predictable quadratic terms in the stopped log expansion. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- A finite combination of centered squares in the same frame is one centered square test. -/
theorem weightedCenteredSquare_sum_smul {ι κ : Type*} [Fintype ι]
    (v : ι → NNReal) (s : Finset κ) (a : κ → ℝ) (c : κ → ι → ℝ) (w : ι → ℝ) :
    weightedCenteredSquare v (fun q => ∑ k ∈ s, a k * c k q) w =
      ∑ k ∈ s, a k * weightedCenteredSquare v (c k) w := by
  simp_rw [weightedCenteredSquare, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Bounded predictable weights give a square-integrable, mean-zero cumulative quadratic test. -/
theorem matrixBrownianWeightedSquareIncrement_grid_memLp_mean {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (m : ℕ)
    {U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ}
    {c : ∀ j, MatrixBrownianPast n (t j) → UpperEntries n}
    (hU : ∀ j, Measurable (U j)) (hc : ∀ j, Measurable (c j))
    {C : ℝ} (hC : 0 ≤ C) (hcB : ∀ j < m, ∀ p q, |c j p q| ≤ C) :
    let Y (ω : Ω) := ∑ j ∈ Finset.range m,
      matrixBrownianWeightedSquareIncrement B H₀ (t j) (t (j+1)-t j) (U j) (c j) ω
    MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro Y
  let d (j : ℕ) := t (j+1)-t j
  let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let V (j : ℕ) (ω : Ω) := ∑ q, 2 * (c j (past j ω) q)^2 * (upperGOEVariance (d j) q : ℝ)^2
  let K (j : ℕ) := ∑ q : UpperIndex n, 2 * C^2 * (upperGOEVariance (d j) q : ℝ)^2
  have hPast (j : ℕ) : AEMeasurable (past j) P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t j) (d j)).aemeasurable
  have hVMeas (j : ℕ) : AEMeasurable (V j) P := by
    have hFn : Measurable (fun p : MatrixBrownianPast n (t j) =>
        ∑ q, 2 * (c j p q)^2 * (upperGOEVariance (d j) q : ℝ)^2) := by
      refine Finset.measurable_sum _ fun q _ => ?_
      exact ((((measurable_pi_apply q).comp (hc j)).pow_const 2).const_mul 2).mul_const _
    exact hFn.comp_aemeasurable (hPast j)
  have hVInt (j : ℕ) (hj : j < m) : Integrable (V j) P := by
    refine (integrable_const (K j)).mono_nonneg (hVMeas j).aestronglyMeasurable
      (ae_of_all _ fun _ => by unfold V; positivity) (ae_of_all _ fun ω => ?_)
    unfold V K
    refine Finset.sum_le_sum fun q _ => ?_
    have hSq := (sq_le_sq₀ (abs_nonneg (c j (past j ω) q)) hC).2 (hcB j hj (past j ω) q)
    rw [sq_abs] at hSq
    gcongr
  let W (j : ℕ) := matrixBrownianWeightedSquareIncrement B H₀ (t j) (d j) (U j) (c j)
  have hLp (j : ℕ) (hj : j < m) : MemLp (W j) 2 P :=
    (memLp_and_integral_matrixBrownianWeightedSquareIncrement_square hB hInd H₀ (t j) (d j)
      (hU j) (hc j) (hVInt j hj)).1
  change MemLp (fun ω => ∑ j ∈ Finset.range m, W j ω) 2 P ∧
    (∫ ω, ∑ j ∈ Finset.range m, W j ω ∂P) = 0
  refine ⟨memLp_finsetSum _ fun j hj => hLp j (Finset.mem_range.1 hj), ?_⟩
  rw [integral_finsetSum _ fun j hj => (hLp j (Finset.mem_range.1 hj)).integrable (by norm_num)]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact (matrixBrownianWeightedSquareIncrement_moments hB hInd H₀ (t j) (d j) (hU j) (hc j)).2.1

/-- On a deterministic grid, each bounded predictable centered diagonal-gap sum is in L²
and has mean zero. -/
theorem matrixBrownianCenteredDiagonalGapSquare_grid_memLp_mean
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (m : ℕ)
    {V : ∀ k, MatrixBrownianPast n (t k) → Matrix.orthogonalGroup (Fin n) ℝ}
    (hV : ∀ k, Measurable (V k))
    {a : ∀ k, MatrixBrownianPast n (t k) → ℝ} (ha : ∀ k, Measurable (a k))
    {C : ℝ} (hC : 0 ≤ C) (haB : ∀ k < m, ∀ p, |a k p| ≤ C)
    {i j : Fin n} (hij : i ≠ j) :
    let Y (ω : Ω) := ∑ k ∈ Finset.range m, matrixBrownianCenteredDiagonalGapSquare B H₀
      (t k) (t (k+1)-t k) (V k) (a k) i j ω
    MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 := by
  obtain ⟨U, hU⟩ := exists_orthogonalConjugation_offDiagonal_eq_half_diagonalDifference hij
  let q : UpperIndex n := ⟨(min i j, max i j), min_le_max⟩
  let c (k : ℕ) (p : MatrixBrownianPast n (t k)) : UpperEntries n := Pi.single q (4 * a k p)
  have hc (k : ℕ) : Measurable (c k) := measurable_diagonalGapSquareWeight q (ha k)
  have hUV (k : ℕ) : Measurable (fun p => U * V k p) := (continuous_const_mul U).measurable.comp (hV k)
  have hC' : 0 ≤ 4 * C := by positivity
  have hcB (k : ℕ) (hk : k < m) (p : MatrixBrownianPast n (t k)) (r : UpperIndex n) :
      |c k p r| ≤ 4 * C := by
    by_cases hr : r = q
    · subst r
      simp only [c, Pi.single_eq_same, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
      exact mul_le_mul_of_nonneg_left (haB k hk p) (by norm_num)
    · simpa [c, Pi.single_apply, hr] using hC'
  dsimp only
  simp_rw [matrixBrownianCenteredDiagonalGapSquare_eq_weighted B H₀ _ _ _ _ hij hU]
  exact matrixBrownianWeightedSquareIncrement_grid_memLp_mean hB hInd H₀ t m hUV hc hC' hcB

end LevyProbe
