module

public import Gaussian.MatrixBrownianRankDyadicLimit
public import Gaussian.MatrixBrownianRankGaussian
public import Gaussian.MatrixBrownianLinearLimitLaw

/-! The product Gaussian law of the actual positive-time rank-noise endpoints. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The rank observations accumulated on the shifted dyadic grid of an interval of length `T`. -/
def matrixBrownianRankDyadicSum {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  matrixBrownianDyadicLinearSum B H₀ s T k (fun _ => matrixBrownianRankTestAt le_rfl i) ω

/-- `universalityperturbation2`: the joint rank observation sum on any shifted dyadic grid
has independent centered Gaussian coordinates, with variance `2 * T / n`. -/
theorem hasLaw_matrixBrownianRankDyadicSum {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k : ℕ) :
    HasLaw (matrixBrownianRankDyadicSum B H₀ s T k)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (2 * T / (n : ℝ≥0))) P := by
  let t := matrixBrownianShiftedDyadicTime s T k
  let v (j : Fin ((2:ℕ)^k)) : ℝ≥0 :=
    ⟨2 * ↑(t (j.val + 1) - t j.val : ℝ≥0) / (n : ℝ), by positivity⟩
  have hV : (∑ j, v j) = 2 * T / (n : ℝ≥0) := by
    have hStep (j : Fin ((2:ℕ)^k)) : t (j.val+1) - t j.val = T / (2:ℝ≥0)^k := by
      change s + matrixBrownianDyadicTime T k (j.val+1) - (s + matrixBrownianDyadicTime T k j.val) = _
      rw [add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step T j.isLt]
    have hv (j : Fin ((2:ℕ)^k)) : v j = 2 * (T / (2:ℝ≥0)^k) / (n : ℝ≥0) := by
      apply NNReal.eq
      change 2 * ↑(t (j.val+1)-t j.val : ℝ≥0) / (n : ℝ) = _
      rw [hStep]
      push_cast
      rfl
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc]
    rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  have h := hasLaw_matrixBrownianRankSum_grid_prefix hB hInd H₀ t
    (monotone_matrixBrownianShiftedDyadicTime s T k) ((2:ℕ)^k)
  change HasLaw (fun ω i => ∑ j : Fin ((2:ℕ)^k), matrixBrownianRankIncrement B H₀ (t j.val) (t (j.val+1)) ω i)
    (Measure.pi fun _ : Fin n => gaussianReal 0 (∑ j, v j)) P at h
  rw [hV] at h
  refine h.congr (ae_of_all _ fun ω => funext fun i => ?_)
  unfold matrixBrownianRankDyadicSum matrixBrownianDyadicLinearSum
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => matrixBrownianRankIncrement B H₀ (t j) (t (j+1)) ω i) ((2:ℕ)^k)).symm

/-- `universalityperturbation2`: the actual rank endpoints on a compact positive-time interval
exist jointly in `L²` and have the same product Gaussian law as their dyadic sums. -/
theorem exists_matrixBrownianRankDyadicL2Limit_hasLaw {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let F := matrixBrownianRankDyadicSum B H₀ s T
    ∃ (hMem : ∀ k i, MemLp (fun ω => F k ω i) 2 P) (Y : Fin n → Lp ℝ 2 P),
      (∀ i, Tendsto (fun k => (hMem k i).toLp (fun ω => F k ω i)) atTop (𝓝 (Y i))) ∧
      HasLaw (fun ω i => Y i ω) (Measure.pi fun _ : Fin n => gaussianReal 0 (2 * T / (n : ℝ≥0))) P := by
  intro H₀ F
  have hEach (i : Fin n) : ∃ (m : ∀ k, MemLp (fun ω => F k ω i) 2 P) (Y : Lp ℝ 2 P),
      Tendsto (fun k => (m k).toLp (fun ω => F k ω i)) atTop (𝓝 Y) :=
    exists_matrixBrownianRankDyadicL2Limit hB hInd x₀ i hs T
  choose m Y hLim using hEach
  exact ⟨fun k i => m i k, Y, hLim, hasLaw_finite_real_pi_of_coordinate_L2
    (fun k i => m i k) hLim (Eventually.of_forall (hasLaw_matrixBrownianRankDyadicSum hB hInd H₀ s T))⟩

end LevyProbe
