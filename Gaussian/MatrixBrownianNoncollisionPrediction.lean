module

public import Gaussian.MatrixBrownianNoncollisionWeights
public import Gaussian.DysonLogQuadraticMoments

/-! The stopped log prediction written as three predictable observations. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The ordered spectrum observed at the end of the available history. -/
def matrixBrownianPastSpectrum {n : ℕ} {t : ℝ≥0} (p : MatrixBrownianPast n t) : Fin n → ℝ :=
  ascendingGOEEigenvalue (matrixBrownianPastUpper p)

theorem measurable_matrixBrownianPastSpectrum {n : ℕ} {t : ℝ≥0} :
    Measurable (matrixBrownianPastSpectrum (n := n) (t := t)) :=
  (continuous_ascendingGOEEigenvalues n).measurable.comp measurable_matrixBrownianPastUpper

/-- The linear term uses the logarithmic gradient multiplied by the active weight. -/
def dysonLogLinearWeight {n : ℕ} (a : ℝ) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  a * dysonLogGapRow d i

/-- The quadratic eigenvalue corrections in the common frame form one upper-entry test. -/
def dysonLogOffDiagonalWeight {n : ℕ} (g a : ℝ) (d : Fin n → ℝ) : UpperEntries n :=
  fun q => ∑ i, dysonLogLinearWeight a d i * clippedDysonRowWeights g d i q

/-- The quadratic log-gap correction for one ordered pair of distinct labels. -/
def dysonLogDiagonalWeight {n : ℕ} (a : ℝ) (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a * (-(4 : ℝ)⁻¹) * ((d i - d j)⁻¹)^2

theorem measurable_dysonLogLinearWeight {n : ℕ} {X : Type*} [MeasurableSpace X]
    {a : X → ℝ} {d : X → Fin n → ℝ} (ha : Measurable a) (hd : Measurable d) :
    Measurable (fun p => dysonLogLinearWeight (a p) (d p)) :=
  Measurable.of_eval fun i => ha.mul (measurable_dysonLogGapRow hd i)

theorem measurable_dysonLogOffDiagonalWeight {n : ℕ} {X : Type*} [MeasurableSpace X]
    {a : X → ℝ} {d : X → Fin n → ℝ} (ha : Measurable a) (hd : Measurable d) (g : ℝ) :
    Measurable (fun p => dysonLogOffDiagonalWeight g (a p) (d p)) := by
  refine Measurable.of_eval fun q => Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_pi_apply i).comp (measurable_dysonLogLinearWeight ha hd)).mul
    ((measurable_pi_apply q).comp (measurable_clippedDysonRowWeights hd g i))

theorem measurable_dysonLogDiagonalWeight {n : ℕ} {X : Type*} [MeasurableSpace X]
    {a : X → ℝ} {d : X → Fin n → ℝ} (ha : Measurable a) (hd : Measurable d) (i j : Fin n) :
    Measurable (fun p => dysonLogDiagonalWeight (a p) (d p) i j) :=
  (ha.mul_const _).mul ((((measurable_pi_apply i).comp hd).sub
    ((measurable_pi_apply j).comp hd)).inv.pow_const 2)

theorem abs_dysonLogLinearWeight_le {n : ℕ} {g a : ℝ} (hg : 0 < g) (ha : |a| ≤ 1)
    {d : Fin n → ℝ} (hGap : a ≠ 0 → ∀ i j, i ≠ j → g ≤ |d i - d j|) (i : Fin n) :
    |dysonLogLinearWeight a d i| ≤ (n : ℝ) * g⁻¹ := by
  by_cases ha0 : a = 0
  · rw [ha0, dysonLogLinearWeight, zero_mul, abs_zero]
    positivity
  · rw [dysonLogLinearWeight, abs_mul]
    exact (mul_le_mul ha (abs_dysonLogGapRow_le hg (hGap ha0) i) (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul _)

theorem abs_dysonLogOffDiagonalWeight_le {n : ℕ} {g a C : ℝ} (hg : 0 < g) (hC : 0 ≤ C)
    {d : Fin n → ℝ} (hc : ∀ i, |dysonLogLinearWeight a d i| ≤ C) (q : UpperIndex n) :
    |dysonLogOffDiagonalWeight g a d q| ≤ (n : ℝ) * C * g⁻¹ := by
  unfold dysonLogOffDiagonalWeight
  calc
    _ ≤ ∑ i, |dysonLogLinearWeight a d i * clippedDysonRowWeights g d i q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, C * g⁻¹ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hc i) (abs_clippedDysonRowWeights_le hg d i q) (abs_nonneg _) hC
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem abs_dysonLogDiagonalWeight_le {n : ℕ} {g a : ℝ} (hg : 0 < g) (ha : |a| ≤ 1)
    {d : Fin n → ℝ} (hGap : a ≠ 0 → ∀ i j, i ≠ j → g ≤ |d i - d j|) (i j : Fin n) :
    |dysonLogDiagonalWeight a d i j| ≤ (4 : ℝ)⁻¹ * (g⁻¹)^2 := by
  by_cases ha0 : a = 0
  · rw [ha0, dysonLogDiagonalWeight, zero_mul, zero_mul, abs_zero]
    positivity
  by_cases hij : i = j
  · subst j
    simp only [dysonLogDiagonalWeight, sub_self, _root_.inv_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, abs_zero]
    positivity
  have hInv : |(d i - d j)⁻¹| ≤ g⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hg (hGap ha0 i j hij)
  rw [dysonLogDiagonalWeight, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ)⁻¹), abs_pow]
  have hSq := pow_le_pow_left₀ (abs_nonneg ((d i - d j)⁻¹)) hInv 2
  calc
    _ ≤ (1 * (4 : ℝ)⁻¹) * (g⁻¹)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hSq (sq_nonneg _) (by positivity)
    _ = _ := by rw [one_mul]

private theorem dysonLogPrediction_split {n : ℕ} (a : ℝ) (d v Q : Fin n → ℝ) (σ : ℝ) :
    a * ((∑ i, dysonLogGapRow d i * (v i + Q i)) - (4 : ℝ)⁻¹ *
      (∑ i, ∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2 * ((v i - v j)^2 - σ))) =
    (∑ i, dysonLogLinearWeight a d i * v i) + (∑ i, dysonLogLinearWeight a d i * Q i) +
      ∑ i, ∑ j, dysonLogDiagonalWeight a d i j * ((v i - v j)^2 - σ) := by
  have hLin : a * (∑ i, dysonLogGapRow d i * (v i + Q i)) =
      (∑ i, dysonLogLinearWeight a d i * v i) + (∑ i, dysonLogLinearWeight a d i * Q i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold dysonLogLinearWeight; ring
  let f (i j : Fin n) := ((d i - d j)⁻¹)^2 * ((v i - v j)^2 - σ)
  have hErase (i : Fin n) : (∑ j ∈ Finset.univ.erase i, f i j) = ∑ j, f i j := by
    simpa [f] using Finset.sum_erase_add (s := Finset.univ) (f := f i) (Finset.mem_univ i)
  change a * ((∑ i, dysonLogGapRow d i * (v i + Q i)) - (4 : ℝ)⁻¹ *
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j)) = _
  simp_rw [hErase, mul_sub, hLin, sub_eq_add_neg]
  congr 1
  rw [← mul_assoc, ← neg_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold f dysonLogDiagonalWeight
  ring

/-- At one step, multiplying the log prediction by a predictable weight distributes it into
one linear term, one centered quadratic upper-entry test, and the centered diagonal gap tests. -/
theorem matrixBrownianDysonLogPredictedIncrement_weighted_eq {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) (F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ) (g : ℝ)
    (a : MatrixBrownianPast n t₀ → ℝ) (ω : Ω) :
    let past (u : Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let V (p : MatrixBrownianPast n t₀) := (F (matrixBrownianPastUpper p))⁻¹
    let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    a past * matrixBrownianDysonLogPredictedIncrement B H₀ t₀ s F g ω =
      (∑ i, dysonLogLinearWeight (a past) (matrixBrownianPastSpectrum past) i *
        symmetricFill (orthogonalConjugation (V past) inc) i i) +
      matrixBrownianWeightedSquareIncrement B H₀ t₀ s V
        (fun p => dysonLogOffDiagonalWeight g (a p) (matrixBrownianPastSpectrum p)) ω +
      ∑ i, ∑ j, matrixBrownianCenteredDiagonalGapSquare B H₀ t₀ s V
        (fun p => dysonLogDiagonalWeight (a p) (matrixBrownianPastSpectrum p) i j) i j ω := by
  intro past V inc
  let d := matrixBrownianPastSpectrum past
  let w := orthogonalConjugation (V past) inc
  let v (i : Fin n) := symmetricFill w i i
  let Q (i : Fin n) := matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω
  have hQ (i : Fin n) : Q i = weightedCenteredSquare (upperGOEVariance s)
      (clippedDysonRowWeights g d i) w := rfl
  have hOff : matrixBrownianWeightedSquareIncrement B H₀ t₀ s V
      (fun p => dysonLogOffDiagonalWeight g (a p) (matrixBrownianPastSpectrum p)) ω =
      ∑ i, dysonLogLinearWeight (a past) d i * Q i := by
    simp_rw [hQ]
    exact weightedCenteredSquare_sum_smul _ _ _ _ _
  rw [hOff]
  have hPred : matrixBrownianDysonLogPredictedIncrement B H₀ t₀ s F g ω =
      (∑ i, dysonLogGapRow d i * (v i + Q i)) - (4 : ℝ)⁻¹ *
      (∑ i, ∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2 * ((v i - v j)^2 - 4*(s : ℝ)/(n : ℝ))) := by
    simp only [matrixBrownianDysonLogPredictedIncrement, dysonLogGapRow, v, w, Q, V,
      orthogonalConjugation_inv_apply]
    rfl
  rw [hPred]
  exact dysonLogPrediction_split (a past) d v Q _

end LevyProbe
