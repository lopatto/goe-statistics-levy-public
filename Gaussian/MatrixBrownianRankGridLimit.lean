module

public import Gaussian.MatrixBrownianRankGrid
public import Gaussian.MatrixBrownianNoncollision
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Mean-square continuity of predictable Dyson rank observations under grid refinement. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The canonical rank tests have continuous paths on any compact interval
bounded away from zero, even when the initial spectrum has repetitions. -/
theorem ae_continuousOn_matrixBrownianRankTest {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω u => B ij u ω) P) (x₀ : UpperEntries n)
    (i : Fin n) {a T : ℝ≥0} (ha : 0 < a) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    ∀ᵐ ω ∂P, ContinuousOn (fun t => ascendingGOERankTest i
      (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω))) (Icc a T) := by
  intro H₀
  have hU : Continuous (realUpperEntries (n := n)) :=
    continuous_pi fun q => Complex.continuous_re.comp
      ((continuous_apply q.val.2).comp (continuous_apply q.val.1))
  filter_upwards [TauCeti.Probability.ae_continuous_matrixBrownian (β := 1) (H₀ := H₀) hB,
    ae_matrixBrownian_simple_positive hB hInd x₀] with ω hc hs
  exact (continuousOn_ascendingGOERankTest i).comp (hU.comp hc).continuousOn
    (fun t ht => hs t (ha.trans_le ht.1))

/-- `universalityperturbation2`: the squared L² error of two rank-observation sums
on a common fine grid tends to zero when their paired deterministic sample times
get uniformly close on a compact positive-time interval. The sample times may
be different coarser left endpoints. -/
theorem tendsto_integral_sq_matrixBrownianRankGridDifference_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω u => B ij u ω) P) (x₀ : UpperEntries n) (i : Fin n)
    {a T : ℝ≥0} (ha : 0 < a) (t r s : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (hEnd : ∀ k, t k (m k) ≤ T)
    (hr : ∀ k j, r k j ≤ t k j) (hs : ∀ k j, s k j ≤ t k j)
    (hLower : ∀ k j, j < m k → a ≤ r k j ∧ a ≤ s k j)
    (hClose : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ j < m k, dist (r k j) (s k j) < δ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let U (k j : ℕ) (p : MatrixBrownianPast n (t k j)) :=
      matrixBrownianRankTestAt (hr k j) i p - matrixBrownianRankTestAt (hs k j) i p
    Tendsto (fun k => ∫ ω, (∑ j ∈ Finset.range (m k),
      matrixBrownianLinearIncrement B H₀ (t k j) (t k (j+1) - t k j) (U k j) ω)^2 ∂P)
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro H₀ U
  let d (k j : ℕ) := t k (j+1) - t k j
  let past (k j : ℕ) (ω : Ω) (u : Iic (t k j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let V (k j : ℕ) (ω : Ω) := ‖U k j (past k j ω)‖^2
  let E (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (m k), (d k j : ℝ) * V k j ω
  have hM (k j : ℕ) : Measurable (U k j) :=
    (measurable_matrixBrownianRankTestAt (hr k j) i).sub
      (measurable_matrixBrownianRankTestAt (hs k j) i)
  have hV (k j : ℕ) (ω : Ω) : V k j ω ≤ 4 := by
    have hW : ‖U k j (past k j ω)‖ ≤ 2 := by
      unfold U
      refine (norm_sub_le _ _).trans ?_
      rw [norm_matrixBrownianRankTestAt, norm_matrixBrownianRankTestAt]
      norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hW 2).trans_eq (by norm_num)
  have hVInt (k j : ℕ) : Integrable (V k j) P := by
    have hp : AEMeasurable (past k j) P := measurable_fst.comp_aemeasurable
      (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t k j) (d k j)).aemeasurable
    exact (integrable_const (4 : ℝ)).mono_nonneg
      (((hM k j).norm.pow_const 2).comp_aemeasurable hp).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (hV k j))
  have hEInt (k : ℕ) : Integrable (E k) P :=
    integrable_finsetSum _ fun j _ => (hVInt k j).const_mul (d k j : ℝ)
  have hSum (k : ℕ) : (∑ j ∈ Finset.range (m k), (d k j : ℝ)) ≤ (T : ℝ) := by
    have hTel : (∑ j ∈ Finset.range (m k), (d k j : ℝ)) = (t k (m k) : ℝ) - (t k 0 : ℝ) := by
      rw [← NNReal.coe_sub (ht k (Nat.zero_le (m k))), ← NNReal.coe_sum]
      exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (Finset.sum_range_tsub (ht k) (m k))
    rw [hTel]
    exact (sub_le_self _ (NNReal.coe_nonneg _)).trans (by exact_mod_cast hEnd k)
  have hE_nonneg (k : ℕ) (ω : Ω) : 0 ≤ E k ω :=
    Finset.sum_nonneg fun j _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hE_le (k : ℕ) (ω : Ω) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ j < m k, V k j ω ≤ C) :
      E k ω ≤ (T : ℝ) * C := by
    calc
      _ ≤ ∑ j ∈ Finset.range (m k), (d k j : ℝ) * C :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (Finset.mem_range.1 hj))
          (NNReal.coe_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hSum k) hC
  have hELim : ∀ᵐ ω ∂P, Tendsto (fun k => E k ω) atTop (𝓝 0) := by
    filter_upwards [ae_continuousOn_matrixBrownianRankTest hB hInd x₀ i (T := T) ha] with ω hω
    let Q (u : ℝ≥0) := ascendingGOERankTest i
      (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B u ω))
    have hQ : UniformContinuousOn Q (Icc a T) := isCompact_Icc.uniformContinuousOn_of_continuous hω
    apply Metric.tendsto_atTop.2
    intro ε hε
    let z := Real.sqrt (ε / (2 * ((T : ℝ)+1)))
    have hz : 0 < z := Real.sqrt_pos.mpr (by positivity)
    have hz2 : z^2 = ε / (2 * ((T : ℝ)+1)) := Real.sq_sqrt (by positivity)
    obtain ⟨δ, hδ, hUC⟩ := (Metric.uniformContinuousOn_iff.1 hQ) z hz
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hClose δ hδ)
    refine ⟨k₀, fun k hk => ?_⟩
    have hv (j : ℕ) (hj : j < m k) : V k j ω ≤ z^2 := by
      have hT : t k j ≤ T := (ht k hj.le).trans (hEnd k)
      have hr' : r k j ∈ Icc a T := ⟨(hLower k j hj).1, (hr k j).trans hT⟩
      have hs' : s k j ∈ Icc a T := ⟨(hLower k j hj).2, (hs k j).trans hT⟩
      have hsmall := hUC (r k j) hr' (s k j) hs' (hk₀ k hk j hj)
      rw [dist_eq_norm] at hsmall
      exact pow_le_pow_left₀ (norm_nonneg _) hsmall.le 2
    have hZ : (T : ℝ) * z^2 < ε := by
      rw [hz2, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * ((T : ℝ)+1))]
      nlinarith [NNReal.coe_nonneg T]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nonneg k ω)]
    exact (hE_le k ω (sq_nonneg _) hv).trans_lt hZ
  have hLim : Tendsto (fun k => ∫ ω, E k ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ : Ω => (0 : ℝ))
        (fun _ => (T : ℝ) * 4) (fun k => (hEInt k).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_nonneg k ω)]
          exact hE_le k ω (by norm_num) (fun j _ => hV k j ω)) hELim
  have hEq (k : ℕ) : (∫ ω, (∑ j ∈ Finset.range (m k),
      matrixBrownianLinearIncrement B H₀ (t k j) (d k j) (U k j) ω)^2 ∂P) =
      (2 / (n : ℝ)) * ∫ ω, E k ω ∂P := by
    rw [integral_sq_matrixBrownianLinearIncrement_grid hB hInd H₀ (t k) (ht k) (m k)
      (fun j => hM k j) (fun j _ => hVInt k j)]
    unfold E
    rw [integral_finsetSum _ (fun j _ => (hVInt k j).const_mul (d k j : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  have hScaled : Tendsto (fun k => (2 / (n : ℝ)) * ∫ ω, E k ω ∂P) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLim.const_mul (2 / (n : ℝ))
  exact hScaled.congr' (Eventually.of_forall fun k => (hEq k).symm)

end LevyProbe
