module

public import Gaussian.MatrixBrownianDyadicLinearity
public import Gaussian.MatrixBrownianDysonGrid

/-! Exact mean-square comparison and integrability of nested Brownian trace sums. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The linear Brownian observations with predictable tests selected at a dyadic grid. -/
def matrixBrownianDyadicLinearSum {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k : ℕ)
    (A : ∀ j, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k j) → Herm ℝ n)
    (ω : Ω) : ℝ :=
  let t := matrixBrownianShiftedDyadicTime s T k
  ∑ j ∈ Finset.range ((2:ℕ)^k), matrixBrownianLinearIncrement B H₀ (t j) (t (j+1)-t j) (A j) ω

/-- The matrix history restricted to a coarse dyadic node has the corresponding endpoint state. -/
theorem matrixBrownianDyadicRefinedTest_state {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k d j : ℕ) (F : UpperEntries n → Herm ℝ n) (ω : Ω) :
    let u := matrixBrownianShiftedDyadicTime s T (k+d) j
    let p (v : Iic u) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    matrixBrownianDyadicRefinedTest s T k d (fun _ q => F (matrixBrownianPastUpper q)) j p =
      F (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B
        (matrixBrownianShiftedDyadicTime s T k (j/2^d)) ω)) := rfl

/-- Square-integrable tests give an `L²` dyadic trace sum. -/
theorem memLp_matrixBrownianDyadicLinearSum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k : ℕ)
    {A : ∀ j, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k j) → Herm ℝ n}
    (hA : ∀ j, Measurable (A j)) :
    let t := matrixBrownianShiftedDyadicTime s T k
    let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    (∀ j < (2:ℕ)^k, Integrable (fun ω => ‖A j (past j ω)‖^2) P) →
    MemLp (matrixBrownianDyadicLinearSum B H₀ s T k A) 2 P := by
  intro t past hInt
  exact memLp_finsetSum _ fun j hj =>
    (memLp_and_integral_matrixBrownianLinearIncrement_square hB hInd H₀ (t j) (t (j+1)-t j) (hA j)
      (hInt j (Finset.mem_range.1 hj))).1

/-- Compare nested dyadic trace sums on the common fine grid. The squared error equals the
variance coefficient of one fine step times the sum of squared differences of the tests. -/
theorem integral_sq_matrixBrownianDyadicLinearSum_difference {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k d : ℕ)
    {A : ∀ i, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k i) → Herm ℝ n}
    {C : ∀ j, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T (k+d) j) → Herm ℝ n}
    (hA : ∀ i, Measurable (A i)) (hC : ∀ j, Measurable (C j)) :
    let u := matrixBrownianShiftedDyadicTime s T (k+d)
    let past (j : ℕ) (ω : Ω) (t : Iic (u j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B t ω
    let D (j : ℕ) (ω : Ω) := matrixBrownianDyadicRefinedTest s T k d A j (past j ω) - C j (past j ω)
    (∀ j < (2:ℕ)^(k+d), Integrable (fun ω => ‖D j ω‖^2) P) →
    (∫ ω, (matrixBrownianDyadicLinearSum B H₀ s T k A ω -
      matrixBrownianDyadicLinearSum B H₀ s T (k+d) C ω)^2 ∂P) =
      (2*((T : ℝ)/(2:ℝ)^(k+d))/(n : ℝ)) * ∑ j ∈ Finset.range ((2:ℕ)^(k+d)), ∫ ω, ‖D j ω‖^2 ∂P := by
  intro u past D hInt
  let m : ℕ := 2^(k+d)
  let A' := matrixBrownianDyadicRefinedTest s T k d A
  have hRef : matrixBrownianDyadicLinearSum B H₀ s T k A = matrixBrownianDyadicLinearSum B H₀ s T (k+d) A' :=
    funext fun ω => matrixBrownianLinearIncrement_dyadic_refine B H₀ s T k d A ω
  rw [hRef]
  have hA' (j : ℕ) : Measurable (A' j) := measurable_matrixBrownianDyadicRefinedTest s T k d hA j
  have hU : Monotone u := monotone_matrixBrownianShiftedDyadicTime s T (k+d)
  have hIso := integral_sq_matrixBrownianLinearIncrement_grid_difference hB hInd H₀ u hU m hA' hC hInt
  change (∫ ω, (matrixBrownianDyadicLinearSum B H₀ s T (k+d) A' ω -
      matrixBrownianDyadicLinearSum B H₀ s T (k+d) C ω)^2 ∂P) =
    ∑ j ∈ Finset.range m, (2*((u (j+1)-u j : ℝ≥0) : ℝ) / (n : ℝ)) * ∫ ω, ‖D j ω‖^2 ∂P at hIso
  rw [hIso, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hStep : u (j+1) - u j = T / (2:ℝ≥0)^(k+d) := by
    change s + matrixBrownianDyadicTime T (k+d) (j+1) - (s + matrixBrownianDyadicTime T (k+d) j) = _
    rw [add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step T (Finset.mem_range.1 hj)]
  rw [hStep, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]

end LevyProbe
