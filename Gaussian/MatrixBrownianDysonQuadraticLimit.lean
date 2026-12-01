module

public import Gaussian.MatrixBrownianDyadicIsometry
public import Gaussian.MatrixBrownianLinearL2Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Vanishing mean-square centered quadratic noise on the Dyson dyadic mesh. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The centered quadratic Dyson increment with a positive gap cutoff is in `L²`. -/
theorem memLp_matrixBrownianDysonQuadraticIncrement {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s d : ℝ≥0) {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ} (hF : Measurable F)
    {g : ℝ} (hg : 0 < g) (i : Fin n) :
    MemLp (matrixBrownianDysonQuadraticIncrement B H₀ s d F g i) 2 P := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let U (p : MatrixBrownianPast n s) := (F (matrixBrownianPastUpper p))⁻¹
  let c (p : MatrixBrownianPast n s) := clippedDysonRowWeights g (ascendingGOEEigenvalue (matrixBrownianPastUpper p)) i
  have hU : Measurable U := (hF.comp measurable_matrixBrownianPastUpper).inv
  have hc : Measurable c := measurable_clippedDysonRowWeights
    ((continuous_ascendingGOEEigenvalues n).measurable.comp measurable_matrixBrownianPastUpper) g i
  let past (ω : Ω) (u : Iic s) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let V (ω : Ω) := ∑ q, 2 * (c (past ω) q)^2 * (upperGOEVariance d q : ℝ)^2
  let C := ∑ q : UpperIndex n, 2 * (g⁻¹)^2 * (upperGOEVariance d q : ℝ)^2
  have hp : AEMeasurable past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ s d).aemeasurable
  have hVmeas : Measurable (fun p => ∑ q, 2 * (c p q)^2 * (upperGOEVariance d q : ℝ)^2) := by
    refine Finset.measurable_sum _ fun q _ => ?_
    exact ((((measurable_pi_apply q).comp hc).pow_const 2).const_mul 2).mul_const _
  have hV : AEMeasurable V P := hVmeas.comp_aemeasurable hp
  have hBnd (ω : Ω) : V ω ≤ C := by
    apply Finset.sum_le_sum
    intro q _
    have hSq := (sq_le_sq₀ (abs_nonneg (c (past ω) q)) (inv_nonneg.mpr hg.le)).2
      (abs_clippedDysonRowWeights_le hg _ i q)
    rw [sq_abs] at hSq
    gcongr
  have hInt : Integrable V P := (integrable_const C).mono_nonneg hV.aestronglyMeasurable
    (ae_of_all _ fun ω => by unfold V; positivity) (ae_of_all _ hBnd)
  exact (memLp_and_integral_matrixBrownianWeightedSquareIncrement_square hB hInd H₀ s d hU hc hInt).1

/-- The sum of centered quadratic Dyson increments over the shifted dyadic grid. -/
def matrixBrownianDysonQuadraticDyadicSum {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k : ℕ) (F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ)
    (g : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  let t := matrixBrownianShiftedDyadicTime s T k
  ∑ j ∈ Finset.range ((2:ℕ)^k), matrixBrownianDysonQuadraticIncrement B H₀ (t j) (t (j+1)-t j) F g i ω

/-- The centered quadratic Dyson grid noise vanishes in probability on a fixed interval. -/
theorem tendstoInMeasure_matrixBrownianDysonQuadraticDyadicSum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ} (hF : Measurable F)
    {g : ℝ} (hg : 0 < g) (i : Fin n) :
    TendstoInMeasure P (fun k => matrixBrownianDysonQuadraticDyadicSum B H₀ s T k F g i) atTop 0 := by
  let Q (k : ℕ) := matrixBrownianDysonQuadraticDyadicSum B H₀ s T k F g i
  let r (k : ℕ) := matrixBrownianShiftedDyadicTime s T k
  let d (k : ℕ) := T/(2:ℝ≥0)^k
  let C := ∑ q : UpperIndex n, 2 * (g⁻¹)^2 * (upperGOEVariance 1 q : ℝ)^2
  have hMem (k : ℕ) : MemLp (Q k) 2 P := memLp_finsetSum _ fun j _ =>
    memLp_matrixBrownianDysonQuadraticIncrement hB hInd H₀ (r k j) (r k (j+1)-r k j) hF hg i
  have hStep (k j : ℕ) (hj : j < (2:ℕ)^k) : r k (j+1)-r k j ≤ d k := by
    change s + matrixBrownianDyadicTime T k (j+1) - (s + matrixBrownianDyadicTime T k j) ≤ _
    rw [add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step T hj]
  have hBound (k : ℕ) : (∫ ω, (Q k ω)^2 ∂P) ≤ C * (d k : ℝ) * (T : ℝ) := by
    have h := integral_sq_matrixBrownianDysonQuadraticIncrement_grid_le hB hInd H₀ (r k)
      (monotone_matrixBrownianShiftedDyadicTime s T k) ((2:ℕ)^k) (d k) (hStep k) hF hg i
    have hTime : (r k ((2:ℕ)^k) : ℝ) - (r k 0 : ℝ) = (T : ℝ) := by
      simp [r, matrixBrownianShiftedDyadicTime, NNReal.coe_add]
    rw [hTime] at h
    exact h
  have hD : Tendsto (fun k => (d k : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa only [d, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, inv_pow, ← div_eq_mul_inv, mul_zero]
      using h.const_mul (T : ℝ)
  let X (k : ℕ) : Lp ℝ 2 P := (hMem k).toLp (Q k)
  have hRight : Tendsto (fun k => C*(d k:ℝ)*(T:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hD.const_mul C).mul_const (T : ℝ)
  have hSq : Tendsto (fun k => ‖X k‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight (fun _ => sq_nonneg _) fun k =>
      (norm_toLp_two_sq_eq_integral (hMem k)).trans_le (hBound k)
  have hLp : Tendsto X atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := ((Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp hSq)
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h
  exact ((tendstoInMeasure_of_tendsto_Lp hLp).congr_left (fun k => (hMem k).coeFn_toLp)).congr_right
    (Lp.coeFn_zero ℝ 2 P)

end LevyProbe
