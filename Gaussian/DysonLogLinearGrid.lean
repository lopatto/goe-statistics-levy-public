module

public import Gaussian.DysonLogRotation

/-! Linear real log noise as a predictable trace test, with deterministic-grid moment bounds. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace LevyProbe

/-- The log gradient in an ordered frame, allowing arbitrary bounded real coordinate weights. -/
def dysonLogLinearTest {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (c : Fin n → ℝ) : Herm ℝ n :=
  Herm.ofPair (orthogonalConjugation U (diagonalEntries c))

/-- A trace test in the ambient coordinates equals the weighted diagonal noise in the frame. -/
theorem inner_dysonLogLinearTest_eq {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (c : Fin n → ℝ) (w : UpperEntries n) :
    inner ℝ (dysonLogLinearTest U c) (Herm.ofPair w) =
      ∑ i, c i * symmetricFill ((orthogonalConjugation U).symm w) i i := by
  rw [dysonLogLinearTest, Herm.inner_eq_trace, toMatrix_ofPair_real_eq_symmetricFill,
    toMatrix_ofPair_real_eq_symmetricFill, symmetricFill_orthogonalConjugation,
    symmetricFill_diagonalEntries, ← orthogonalConjugation_inv_apply,
    symmetricFill_orthogonalConjugation]
  have hInv : (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    change star (U : Matrix (Fin n) (Fin n) ℝ) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hInv, Matrix.transpose_transpose]
  let V : Matrix (Fin n) (Fin n) ℝ := U
  let D := Matrix.diagonal c
  let W := symmetricFill w
  change (V * D * Vᵀ * W).trace = ∑ i, c i * (Vᵀ * W * V) i i
  calc
    _ = (V * (D * (Vᵀ * W))).trace := by simp only [Matrix.mul_assoc]
    _ = (D * (Vᵀ * W) * V).trace := Matrix.trace_mul_comm _ _
    _ = (D * (Vᵀ * W * V)).trace := by rw [Matrix.mul_assoc]
    _ = _ := by simp [D, Matrix.trace, Matrix.diagonal_mul]

/-- The Hilbert–Schmidt variance coefficient of the gradient test is the sum of squared
coordinate weights. -/
theorem norm_sq_dysonLogLinearTest {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (c : Fin n → ℝ) : ‖dysonLogLinearTest U c‖^2 = ∑ i, (c i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (dysonLogLinearTest U c)
    (Herm.ofPair (orthogonalConjugation U (diagonalEntries c))) = _
  rw [inner_dysonLogLinearTest_eq, ContinuousLinearEquiv.symm_apply_apply,
    symmetricFill_diagonalEntries]
  simp [pow_two]

/-- The weighted diagonal log noise has zero mean and a uniform L² bound on a deterministic
grid for a measurable ambient test, including tests weighted by a sampled-stop indicator. -/
theorem matrixBrownianDysonLogLinear_grid_moments {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    {U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ}
    {c : ∀ j, MatrixBrownianPast n (t j) → Fin n → ℝ}
    (hMeas : ∀ j, Measurable (fun p => dysonLogLinearTest (U j p) (c j p)))
    {C : ℝ} (hC : 0 ≤ C) (hcB : ∀ j < m, ∀ p i, |c j p i| ≤ C) :
    let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let inc (j : ℕ) (ω : Ω) := realUpperEntries
      (TauCeti.Probability.matrixBrownian 1 n H₀ B (t (j+1)) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
    let Y (ω : Ω) := ∑ j ∈ Finset.range m, ∑ i, c j (past j ω) i *
      symmetricFill ((orthogonalConjugation (U j (past j ω))).symm (inc j ω)) i i
    MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      (∫ ω, (Y ω)^2 ∂P) ≤
        (2 / (n : ℝ)) * ((n : ℝ) * C^2) * ((t m : ℝ) - (t 0 : ℝ)) := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro past inc Y
  let d (j : ℕ) := t (j+1) - t j
  let T (j : ℕ) (p : MatrixBrownianPast n (t j)) := dysonLogLinearTest (U j p) (c j p)
  let L (j : ℕ) := matrixBrownianLinearIncrement B H₀ (t j) (d j) (T j)
  let K := (n : ℝ) * C^2
  have hT (j : ℕ) : Measurable (T j) := hMeas j
  have hTb (j : ℕ) (hj : j < m) (p : MatrixBrownianPast n (t j)) : ‖T j p‖^2 ≤ K := by
    unfold T
    rw [norm_sq_dysonLogLinearTest]
    calc
      _ ≤ ∑ _i : Fin n, C^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs (c j p i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcB j hj p i) 2
      _ = _ := by simp [K, Finset.sum_const, nsmul_eq_mul]
  have hInt (j : ℕ) (hj : j < m) : Integrable (fun ω => ‖T j (past j ω)‖^2) P := by
    have hPast : AEMeasurable (past j) P := measurable_fst.comp_aemeasurable
      (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t j) (d j)).aemeasurable
    exact (integrable_const K).mono_nonneg
      (((hT j).norm.pow_const 2).comp_aemeasurable hPast).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun ω => hTb j hj (past j ω))
  have hL (j : ℕ) (hj : j < m) : MemLp (L j) 2 P :=
    (memLp_and_integral_matrixBrownianLinearIncrement_square hB hInd H₀ (t j) (d j)
      (hT j) (hInt j hj)).1
  have hTime (j : ℕ) : t j + d j = t (j+1) := add_tsub_cancel_of_le (ht (Nat.le_succ j))
  have hY : Y = fun ω => ∑ j ∈ Finset.range m, L j ω := by
    funext ω
    unfold Y
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold L matrixBrownianLinearIncrement T inc
    rw [inner_dysonLogLinearTest_eq, hTime]
  rw [hY]
  refine ⟨memLp_finsetSum _ (fun j hj => hL j (Finset.mem_range.1 hj)), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun j hj => (hL j (Finset.mem_range.1 hj)).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact integral_matrixBrownianLinearIncrement_eq_zero hB hInd H₀ (t j) (d j) (hT j)
  have hExact := integral_sq_matrixBrownianLinearIncrement_grid hB hInd H₀ t ht m hT hInt
  change (∫ ω, (∑ j ∈ Finset.range m, L j ω)^2 ∂P) =
    ∑ j ∈ Finset.range m, (2*(d j : ℝ)/(n : ℝ)) * ∫ ω, ‖T j (past j ω)‖^2 ∂P at hExact
  rw [hExact]
  have hSum : (∑ j ∈ Finset.range m, (d j : ℝ)) = (t m : ℝ) - (t 0 : ℝ) := by
    rw [← NNReal.coe_sub (ht (Nat.zero_le m)), ← NNReal.coe_sum]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (Finset.sum_range_tsub ht m)
  calc
    _ ≤ ∑ j ∈ Finset.range m, (2*(d j : ℝ)/(n : ℝ))*K := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using integral_mono (hInt j (Finset.mem_range.1 hj)) (integrable_const K)
        (fun ω => hTb j (Finset.mem_range.1 hj) (past j ω))
    _ = _ := by
      have hMul (j : ℕ) :
          (2*(d j : ℝ)/(n : ℝ))*K = ((2/(n : ℝ))*K)*(d j : ℝ) := by ring
      simp_rw [hMul, ← Finset.mul_sum, hSum]
      rfl

end LevyProbe
