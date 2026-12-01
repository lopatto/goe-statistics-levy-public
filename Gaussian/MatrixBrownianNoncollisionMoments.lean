module

public import Gaussian.DysonLogPredictableTrace
public import Gaussian.MatrixBrownianNoncollisionPrediction
import Mathlib.Algebra.Order.Chebyshev

/-! Mean and uniform second-moment control for the complete sampled log prediction. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

private theorem grid_sum_square_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {D : ι → Ω → ℝ} (hD : ∀ i, MemLp (D i) 2 P)
    {K : ℝ} (hK : ∀ i, (∫ ω, (D i ω)^2 ∂P) ≤ K) :
    (∫ ω, (∑ i, D i ω)^2 ∂P) ≤ (Fintype.card ι : ℝ)^2 * K := by
  let E (ω : Ω) := ∑ i, D i ω
  have hE : MemLp E 2 P := memLp_finsetSum _ fun i _ => hD i
  have hInt : Integrable (fun ω => ∑ i, (D i ω)^2) P :=
    integrable_finsetSum _ fun i _ => (hD i).integrable_sq
  calc
    _ ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ i, (D i ω)^2 ∂P := by
      refine integral_mono hE.integrable_sq (hInt.const_mul _) (fun ω => ?_)
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => D i ω))
    _ = (Fintype.card ι : ℝ) * ∑ i, ∫ ω, (D i ω)^2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hD i).integrable_sq]
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hK i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc]

/-- The complete stopped prediction has mean zero and a second-moment bound uniform over
all deterministic grids up to a fixed time, on any compact simple-spectrum region. -/
theorem exists_matrixBrownianDysonLogStoppedPrediction_grid_moments {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ} (hF : Measurable F)
    {K : Set (UpperEntries n)} (hK : IsCompact K)
    (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x)) {g : ℝ} (hg : 0 < g) (T : ℝ≥0) :
    ∃ C ≥ 0, ∀ (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ), t m ≤ T →
      let x (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
      let Good (ω : Ω) (j : ℕ) := x j ω ∈ K
      let Y (ω : Ω) := ∑ j ∈ Finset.range m, dysonGridActive (Good ω) j *
        matrixBrownianDysonLogPredictedIncrement B H₀ (t j) (t (j+1)-t j) F g ω
      MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 ∧ (∫ ω, (Y ω)^2 ∂P) ≤ C := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  obtain ⟨r, hr, hGap⟩ := exists_pos_uniform_ascendingGOE_gap hK hSimple
  let L₀ := (n : ℝ) * r⁻¹
  let Q₀ := (n : ℝ) * L₀ * g⁻¹
  let D₀ := (4 : ℝ)⁻¹ * (r⁻¹)^2
  let L₁ := (2 / (n : ℝ)) * ((n : ℝ) * L₀^2) * (T : ℝ)
  let Q₁ := (∑ q : UpperIndex n, 2 * Q₀^2 * (upperGOEVariance 1 q : ℝ)^2) * (T : ℝ) * (T : ℝ)
  let D₁ := (∑ q : UpperIndex n, 2 * (4 * D₀)^2 * (upperGOEVariance 1 q : ℝ)^2) * (T : ℝ) * (T : ℝ)
  let S₁ := (Fintype.card (Fin n × Fin n) : ℝ)^2 * D₁
  have hL₀ : 0 ≤ L₀ := by unfold L₀; positivity
  have hQ₀ : 0 ≤ Q₀ := by unfold Q₀; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hD₁ : 0 ≤ D₁ := by unfold D₁; positivity
  refine ⟨3 * (L₁ + Q₁ + S₁), by unfold L₁ Q₁ S₁; positivity, ?_⟩
  intro t ht m hm x Good Y
  let a (j : ℕ) := matrixBrownianDysonLogPrefixWeight K t ht j
  let U (j : ℕ) (p : MatrixBrownianPast n (t j)) := F (matrixBrownianPastUpper p)
  let V (j : ℕ) (p : MatrixBrownianPast n (t j)) := (U j p)⁻¹
  let c (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
    dysonLogLinearWeight (a j p) (matrixBrownianPastSpectrum p)
  let e (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
    dysonLogOffDiagonalWeight g (a j p) (matrixBrownianPastSpectrum p)
  let f (i l : Fin n) (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
    dysonLogDiagonalWeight (a j p) (matrixBrownianPastSpectrum p) i l
  have ha (j : ℕ) : Measurable (a j) := measurable_matrixBrownianDysonLogPrefixWeight hK.isClosed.measurableSet t ht j
  have hU (j : ℕ) : Measurable (U j) := hF.comp measurable_matrixBrownianPastUpper
  have hV (j : ℕ) : Measurable (V j) := continuous_inv.measurable.comp (hU j)
  have hc (j : ℕ) : Measurable (c j) := measurable_dysonLogLinearWeight (ha j) measurable_matrixBrownianPastSpectrum
  have he (j : ℕ) : Measurable (e j) := measurable_dysonLogOffDiagonalWeight (ha j) measurable_matrixBrownianPastSpectrum g
  have hf (i l : Fin n) (j : ℕ) : Measurable (f i l j) :=
    measurable_dysonLogDiagonalWeight (ha j) measurable_matrixBrownianPastSpectrum i l
  have haB (j : ℕ) (p : MatrixBrownianPast n (t j)) : |a j p| ≤ 1 :=
    abs_matrixBrownianDysonLogPrefixWeight_le K t ht j p
  have hActive (j : ℕ) (p : MatrixBrownianPast n (t j)) (hp : a j p ≠ 0)
      (i l : Fin n) (hil : i ≠ l) : r ≤ |matrixBrownianPastSpectrum p i - matrixBrownianPastSpectrum p l| :=
    hGap _ (matrixBrownianPastUpper_mem_of_dysonLogPrefixWeight_ne_zero hp) i l hil
  have hcB (j : ℕ) (p : MatrixBrownianPast n (t j)) (i : Fin n) : |c j p i| ≤ L₀ :=
    abs_dysonLogLinearWeight_le hr (haB j p) (hActive j p) i
  have heB (j : ℕ) (p : MatrixBrownianPast n (t j)) (q : UpperIndex n) : |e j p q| ≤ Q₀ :=
    abs_dysonLogOffDiagonalWeight_le hg hL₀ (hcB j p) q
  have hfB (i l : Fin n) (j : ℕ) (p : MatrixBrownianPast n (t j)) : |f i l j p| ≤ D₀ :=
    abs_dysonLogDiagonalWeight_le hr (haB j p) (hActive j p) i l
  have hMesh (j : ℕ) (hj : j < m) : t (j+1)-t j ≤ T :=
    (tsub_le_self).trans ((ht hj).trans hm)
  have hElapsed : (t m : ℝ) - (t 0 : ℝ) ≤ (T : ℝ) :=
    (sub_le_self _ (t 0).2).trans hm
  let Δ (j : ℕ) := t (j+1)-t j
  let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let inc (j : ℕ) (ω : Ω) := realUpperEntries
    (TauCeti.Probability.matrixBrownian 1 n H₀ B (t (j+1)) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
  let Lstep (j : ℕ) (ω : Ω) := ∑ i, c j (past j ω) i *
    symmetricFill ((orthogonalConjugation (U j (past j ω))).symm (inc j ω)) i i
  let Qstep (j : ℕ) := matrixBrownianWeightedSquareIncrement B H₀ (t j) (Δ j) (V j) (e j)
  let L (ω : Ω) := ∑ j ∈ Finset.range m, Lstep j ω
  let Q (ω : Ω) := ∑ j ∈ Finset.range m, Qstep j ω
  let Dstep (ij : Fin n × Fin n) (j : ℕ) :=
    matrixBrownianCenteredDiagonalGapSquare B H₀ (t j) (Δ j) (V j) (f ij.1 ij.2 j) ij.1 ij.2
  let D (ij : Fin n × Fin n) (ω : Ω) := ∑ j ∈ Finset.range m, Dstep ij j ω
  let S (ω : Ω) := ∑ ij, D ij ω
  have hTrace (j : ℕ) : Measurable (fun p => dysonLogLinearTest (U j p) (c j p)) :=
    measurable_dysonLogLinearTest (U := U j) (c := c j) (hU j) (hc j)
  have hL := matrixBrownianDysonLogLinear_grid_moments hB hInd H₀ t ht m hTrace hL₀ (fun j _ => hcB j)
  have hLB : (∫ ω, (L ω)^2 ∂P) ≤ L₁ := hL.2.2.trans (by unfold L₁; gcongr)
  have hQ := matrixBrownianWeightedSquareIncrement_grid_memLp_mean hB hInd H₀ t m hV he hQ₀ (fun j _ => heB j)
  have hQB : (∫ ω, (Q ω)^2 ∂P) ≤ Q₁ :=
    (integral_sq_matrixBrownianWeightedSquareIncrement_grid_le hB hInd H₀ t ht m T hMesh hQ₀ hV he
      (fun j _ => heB j)).trans (by unfold Q₁; gcongr)
  have hD (ij : Fin n × Fin n) : MemLp (D ij) 2 P ∧ (∫ ω, D ij ω ∂P) = 0 ∧
      (∫ ω, (D ij ω)^2 ∂P) ≤ D₁ := by
    obtain ⟨i, l⟩ := ij
    by_cases hil : i = l
    · subst l
      have hZero : D (i,i) = 0 := by
        funext ω
        simp [D, Dstep, f, matrixBrownianCenteredDiagonalGapSquare, dysonLogDiagonalWeight]
      rw [hZero]
      exact ⟨MemLp.zero, by simp, by simpa using hD₁⟩
    obtain ⟨hmLp, hmean⟩ := matrixBrownianCenteredDiagonalGapSquare_grid_memLp_mean hB hInd H₀ t m hV
      (hf i l) hD₀ (fun j _ => hfB i l j) hil
    refine ⟨hmLp, hmean, ?_⟩
    exact (integral_sq_matrixBrownianCenteredDiagonalGapSquare_grid_le hB hInd H₀ t ht m T hMesh hV
      (hf i l) hD₀ (fun j _ => hfB i l j) hil).trans (by unfold D₁; gcongr)
  have hSLp : MemLp S 2 P := memLp_finsetSum _ fun ij _ => (hD ij).1
  have hSMean : (∫ ω, S ω ∂P) = 0 := by
    unfold S
    rw [integral_finsetSum _ fun ij _ => (hD ij).1.integrable (by norm_num)]
    exact Finset.sum_eq_zero fun ij _ => (hD ij).2.1
  have hSB : (∫ ω, (S ω)^2 ∂P) ≤ S₁ := grid_sum_square_le (fun ij => (hD ij).1) fun ij => (hD ij).2.2
  have hY : Y = fun ω => L ω + Q ω + S ω := by
    funext ω
    have hTime (j : ℕ) : t j + Δ j = t (j+1) := add_tsub_cancel_of_le (ht (Nat.le_succ j))
    have hStep (j : ℕ) : dysonGridActive (Good ω) j *
        matrixBrownianDysonLogPredictedIncrement B H₀ (t j) (Δ j) F g ω =
      Lstep j ω + Qstep j ω + ∑ ij, Dstep ij j ω := by
      have haEq := matrixBrownianDysonLogPrefixWeight_eq_active (K := K) t ht j
        (fun u => TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
      change a j (past j ω) = dysonGridActive (Good ω) j at haEq
      rw [← haEq, Fintype.sum_prod_type]
      simpa only [Lstep, Qstep, c, e, V, U, Dstep, f, past, inc, hTime, orthogonalConjugation_inv_apply] using
        matrixBrownianDysonLogPredictedIncrement_weighted_eq B H₀ (t j) (Δ j) F g (a j) ω
    calc
      _ = ∑ j ∈ Finset.range m, (Lstep j ω + Qstep j ω + ∑ ij, Dstep ij j ω) :=
        Finset.sum_congr rfl fun j _ => hStep j
      _ = L ω + Q ω + S ω := by
        unfold L Q S D
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact congrArg (fun w : ℝ => (∑ j ∈ Finset.range m, Lstep j ω) +
          (∑ j ∈ Finset.range m, Qstep j ω) + w) Finset.sum_comm
  have hLLp : MemLp L 2 P := hL.1
  have hQLp : MemLp Q 2 P := hQ.1
  have hLI := hLLp.integrable (by norm_num)
  have hQI := hQLp.integrable (by norm_num)
  have hSI := hSLp.integrable (by norm_num)
  have hLQ : Integrable (fun ω => L ω + Q ω) P := hLI.add hQI
  have hLMean : (∫ ω, L ω ∂P) = 0 := hL.2.1
  have hQMean : (∫ ω, Q ω ∂P) = 0 := hQ.2
  have hLQsq : Integrable (fun ω => (L ω)^2 + (Q ω)^2) P :=
    hLLp.integrable_sq.add hQLp.integrable_sq
  rw [hY]
  refine ⟨(hLLp.add hQLp).add hSLp, ?_, ?_⟩
  · change (∫ ω, (L ω + Q ω) + S ω ∂P) = 0
    rw [integral_add hLQ hSI, integral_add hLI hQI, hLMean, hQMean, hSMean]
    simp
  calc
    _ ≤ ∫ ω, 3 * ((L ω)^2 + (Q ω)^2 + (S ω)^2) ∂P := by
      apply integral_mono ((hLLp.add hQLp).add hSLp).integrable_sq
        (((hLLp.integrable_sq.add hQLp.integrable_sq).add hSLp.integrable_sq).const_mul 3)
      intro ω
      change (L ω + Q ω + S ω)^2 ≤ 3 * ((L ω)^2 + (Q ω)^2 + (S ω)^2)
      nlinarith [sq_nonneg (L ω - Q ω), sq_nonneg (L ω - S ω), sq_nonneg (Q ω - S ω)]
    _ = 3 * ((∫ ω, (L ω)^2 ∂P) + (∫ ω, (Q ω)^2 ∂P) + ∫ ω, (S ω)^2 ∂P) := by
      rw [integral_const_mul,
        integral_add hLQsq hSLp.integrable_sq,
        integral_add hLLp.integrable_sq hQLp.integrable_sq]
    _ ≤ _ := by gcongr

end LevyProbe
