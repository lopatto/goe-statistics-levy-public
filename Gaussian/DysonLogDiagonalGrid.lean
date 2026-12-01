module

public import Gaussian.DysonLogRotation

/-! Predictable centered diagonal-gap squares on the real matrix Brownian grid. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- One predictably weighted diagonal-gap square, centered by its exact conditional Gaussian
variance. The coefficient can include the indicator of a sampled safe prefix. -/
def matrixBrownianCenteredDiagonalGapSquare {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0)
    (V : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ)
    (a : MatrixBrownianPast n t₀ → ℝ) (i j : Fin n) (ω : Ω) : ℝ :=
  let past (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let W := symmetricFill (orthogonalConjugation (V past) inc)
  a past * ((W i i - W j j)^2 - 4 * (s : ℝ) / (n : ℝ))

/-- A diagonal-gap test can be written as a single centered square in a rotated frame. -/
theorem matrixBrownianCenteredDiagonalGapSquare_eq_weighted {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0)
    (V : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ)
    (a : MatrixBrownianPast n t₀ → ℝ) {i j : Fin n} (hij : i ≠ j)
    {U : Matrix.orthogonalGroup (Fin n) ℝ}
    (hU : ∀ w : UpperEntries n, symmetricFill (orthogonalConjugation U w) i j =
      (symmetricFill w i i - symmetricFill w j j) / 2) (ω : Ω) :
    matrixBrownianCenteredDiagonalGapSquare B H₀ t₀ s V a i j ω =
      matrixBrownianWeightedSquareIncrement B H₀ t₀ s (fun p => U * V p)
        (fun p => Pi.single (⟨(min i j, max i j), min_le_max⟩ : UpperIndex n) (4 * a p)) ω := by
  classical
  let q : UpperIndex n := ⟨(min i j, max i j), min_le_max⟩
  have hq : q.val.1 ≠ q.val.2 := by
    change min i j ≠ max i j
    rcases le_total i j with h | h
    · simpa only [min_eq_left h, max_eq_right h] using hij
    · simpa only [min_eq_right h, max_eq_left h] using hij.symm
  have hv : (upperGOEVariance s q : ℝ) = (s : ℝ) / (n : ℝ) := by
    rw [coe_upperGOEVariance, ite_eq_right hq, mul_one_div]
  let past (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let w := orthogonalConjugation (V past) inc
  change a past * ((symmetricFill w i i - symmetricFill w j j)^2 - 4 * (s : ℝ) / (n : ℝ)) =
    weightedCenteredSquare (upperGOEVariance s) (Pi.single q (4 * a past))
      (orthogonalConjugation (U * V past) inc)
  rw [orthogonalConjugation_mul_apply]
  change _ = weightedCenteredSquare (upperGOEVariance s) (Pi.single q (4 * a past))
      (orthogonalConjugation U w)
  unfold weightedCenteredSquare
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change _ = 4 * a past * ((symmetricFill (orthogonalConjugation U w) i j)^2 -
    (upperGOEVariance s q : ℝ))
  rw [hU, hv]
  ring

/-- The single-coordinate weight for the rotated diagonal gap is measurable. -/
theorem measurable_diagonalGapSquareWeight {n : ℕ} {X : Type*} [MeasurableSpace X]
    (q : UpperIndex n) {a : X → ℝ} (ha : Measurable a) :
    Measurable (fun p => Pi.single q (4 * a p) : X → UpperEntries n) := by
  classical
  apply measurable_pi_iff.mpr
  intro r
  by_cases hr : r = q
  · subst r
    simpa only [Pi.single_eq_same] using ha.const_mul 4
  · simpa only [Pi.single_apply, if_neg hr] using (measurable_const (a := (0 : ℝ)))

/-- The predictably weighted centered diagonal-gap square has mean zero on every step. -/
theorem integral_matrixBrownianCenteredDiagonalGapSquare_eq_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) {V : MatrixBrownianPast n t₀ → Matrix.orthogonalGroup (Fin n) ℝ}
    (hV : Measurable V) {a : MatrixBrownianPast n t₀ → ℝ} (ha : Measurable a)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, matrixBrownianCenteredDiagonalGapSquare B H₀ t₀ s V a i j ω ∂P) = 0 := by
  obtain ⟨U, hU⟩ := exists_orthogonalConjugation_offDiagonal_eq_half_diagonalDifference hij
  let q : UpperIndex n := ⟨(min i j, max i j), min_le_max⟩
  let c (p : MatrixBrownianPast n t₀) : UpperEntries n := Pi.single q (4 * a p)
  have hc : Measurable c := measurable_diagonalGapSquareWeight q ha
  have hUV : Measurable (fun p => U * V p) := (continuous_const_mul U).measurable.comp hV
  simp_rw [matrixBrownianCenteredDiagonalGapSquare_eq_weighted B H₀ t₀ s V a hij hU]
  exact (matrixBrownianWeightedSquareIncrement_moments hB hInd H₀ t₀ s hUV hc).2.1

/-- Bounded predictable weights give a vanishing mean-square diagonal-log fluctuation
on deterministic meshes with bounded elapsed time. -/
theorem integral_sq_matrixBrownianCenteredDiagonalGapSquare_grid_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (δ : ℝ≥0)
    (hMesh : ∀ k < m, t (k+1) - t k ≤ δ)
    {V : ∀ k, MatrixBrownianPast n (t k) → Matrix.orthogonalGroup (Fin n) ℝ}
    (hV : ∀ k, Measurable (V k))
    {a : ∀ k, MatrixBrownianPast n (t k) → ℝ} (ha : ∀ k, Measurable (a k))
    {C : ℝ} (hC : 0 ≤ C) (haB : ∀ k < m, ∀ p, |a k p| ≤ C)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, (∑ k ∈ Finset.range m, matrixBrownianCenteredDiagonalGapSquare B H₀
      (t k) (t (k+1)-t k) (V k) (a k) i j ω)^2 ∂P) ≤
      (∑ q : UpperIndex n, 2 * (4 * C)^2 * (upperGOEVariance 1 q : ℝ)^2) *
        (δ : ℝ) * ((t m : ℝ) - (t 0 : ℝ)) := by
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
  simp_rw [matrixBrownianCenteredDiagonalGapSquare_eq_weighted B H₀ _ _
    _ _ hij hU]
  exact integral_sq_matrixBrownianWeightedSquareIncrement_grid_le hB hInd H₀ t ht m δ hMesh
    hC' hUV hc hcB

end LevyProbe
