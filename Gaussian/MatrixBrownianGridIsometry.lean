module

public import Gaussian.MatrixBrownianCovariance

/-! Exact isometry for predictable matrix Brownian observations on a deterministic grid. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- Extract the earlier path and its next real upper increment from any past that includes both. -/
def matrixBrownianSegmentFromPast {n : ℕ} {s d t : ℝ≥0} (h : s+d ≤ t)
    (p : MatrixBrownianPast n t) : MatrixBrownianPast n s × UpperEntries n :=
  let hs : s ≤ t := (le_self_add (a := s) (b := d)).trans h
  (fun u => p ⟨u.val, u.property.trans hs⟩, realUpperEntries (p ⟨s+d, h⟩ - p ⟨s, hs⟩))

theorem measurable_matrixBrownianSegmentFromPast {n : ℕ} {s d t : ℝ≥0}
    (h : s+d ≤ t) : Measurable (matrixBrownianSegmentFromPast (n := n) h) := by
  let hs : s ≤ t := (le_self_add (a := s) (b := d)).trans h
  have hR : Measurable (fun p : MatrixBrownianPast n t => (matrixBrownianSegmentFromPast h p).1) :=
    Measurable.of_eval fun u => measurable_pi_apply (⟨u.val, u.property.trans hs⟩ : Iic t)
  have hI : Measurable (fun p : MatrixBrownianPast n t => (matrixBrownianSegmentFromPast h p).2) := by
    apply measurable_pi_iff.mpr
    intro q
    let ev (u : Iic t) : MatrixBrownianPast n t → ℂ :=
      fun p => p u q.val.1 q.val.2
    have hEv (u : Iic t) : Measurable (ev u) :=
      (measurable_pi_apply q.val.2).comp ((measurable_pi_apply q.val.1).comp (measurable_pi_apply u))
    exact Complex.continuous_re.measurable.comp ((hEv ⟨s+d, h⟩).sub (hEv ⟨s, hs⟩))
  exact hR.prodMk hI

private theorem measurable_factor_matrixBrownianLinearIncrement {n : ℕ} {s d t : ℝ≥0}
    (h : s+d ≤ t) {T : MatrixBrownianPast n s → Herm ℝ n} (hT : Measurable T) :
    ∃ F : MatrixBrownianPast n t → ℝ, Measurable F ∧
      ∀ {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
        (H₀ : Matrix (Fin n) (Fin n) ℂ) (ω : Ω),
          matrixBrownianLinearIncrement B H₀ s d T ω =
            F (fun u : Iic t => TauCeti.Probability.matrixBrownian 1 n H₀ B u ω) := by
  let S := matrixBrownianSegmentFromPast (n := n) h
  let F (p : MatrixBrownianPast n t) := inner ℝ (T (S p).1) (Herm.ofPair (S p).2)
  have hS : Measurable S := measurable_matrixBrownianSegmentFromPast h
  refine ⟨F, (hT.comp hS.fst).inner ((Herm.measurable_ofPair n).comp hS.snd), ?_⟩
  intros
  rfl

/-- Observations of two nonoverlapping deterministic increments have zero cross expectation.
The later test may depend on all earlier observations. -/
theorem integral_matrixBrownianLinearIncrement_mul_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s d t e : ℝ≥0} (h : s+d ≤ t) {T : MatrixBrownianPast n s → Herm ℝ n}
    {U : MatrixBrownianPast n t → Herm ℝ n} (hT : Measurable T) (hU : Measurable U) :
    (∫ ω, matrixBrownianLinearIncrement B H₀ s d T ω *
      matrixBrownianLinearIncrement B H₀ t e U ω ∂P) = 0 := by
  obtain ⟨F, hF, hEq⟩ := measurable_factor_matrixBrownianLinearIncrement h hT
  have hMeas : Measurable (fun p => F p • U p) := hF.smul hU
  have hMean := integral_matrixBrownianLinearIncrement_eq_zero hB hInd H₀ t e hMeas
  rw [← hMean]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [hEq B H₀ ω]
  simp only [matrixBrownianLinearIncrement, real_inner_smul_left]

/-- A finite sum of square-integrable increments with zero cross expectations has second moment
equal to the sum of the individual second moments. -/
theorem integral_sq_finsetSum_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {m : ℕ}
    (hY : ∀ j ∈ Finset.range m, MemLp (Y j) 2 P)
    (hCross : ∀ j k, j < k → k < m → (∫ ω, Y j ω * Y k ω ∂P) = 0) :
    (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) =
      ∑ j ∈ Finset.range m, ∫ ω, (Y j ω)^2 ∂P := by
  have hInt (j) (hj : j ∈ Finset.range m) (k) (hk : k ∈ Finset.range m) :
      Integrable (fun ω => Y j ω * Y k ω) P :=
    (hY j hj).integrable_mul (hY k hk)
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ (fun k hk => hInt j hj k hk))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum _ (fun k hk => hInt j hj k hk)]
  refine Finset.sum_eq_single j (fun k hk hkj => ?_) (fun h => (h hj).elim)
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · simpa only [mul_comm] using hCross k j hlt (Finset.mem_range.1 hj)
  · exact hCross j k hgt (Finset.mem_range.1 hk)

/-- The exact finite-grid Itô isometry with covariance 2/n and Hilbert–Schmidt test norm.
Predictable stopped tests are included by multiplying them by measurable past indicators. -/
theorem integral_sq_matrixBrownianLinearIncrement_grid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    {T : ∀ j, MatrixBrownianPast n (t j) → Herm ℝ n} (hT : ∀ j, Measurable (T j)) :
    let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let d (j : ℕ) := t (j+1) - t j
    (∀ j < m, Integrable (fun ω => ‖T j (past j ω)‖^2) P) →
    (∫ ω, (∑ j ∈ Finset.range m, matrixBrownianLinearIncrement B H₀ (t j) (d j) (T j) ω)^2 ∂P) =
      ∑ j ∈ Finset.range m, (2*(d j : ℝ) / (n : ℝ)) * ∫ ω, ‖T j (past j ω)‖^2 ∂P := by
  intro past d hInt
  let Y (j) := matrixBrownianLinearIncrement B H₀ (t j) (d j) (T j)
  have hL (j : ℕ) (hj : j < m) := memLp_and_integral_matrixBrownianLinearIncrement_square
    hB hInd H₀ (t j) (d j) (hT j) (hInt j hj)
  have hCross (j k : ℕ) (hjk : j < k) (_hk : k < m) : (∫ ω, Y j ω * Y k ω ∂P) = 0 := by
    have hTime (j : ℕ) : t j + d j = t (j+1) :=
      add_tsub_cancel_of_le (ht (Nat.le_succ j))
    have hOrder : t j + d j ≤ t k := (hTime j).le.trans (ht hjk)
    exact integral_matrixBrownianLinearIncrement_mul_eq_zero hB hInd H₀ hOrder (hT j) (hT k)
  change (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) = _
  rw [integral_sq_finsetSum_of_uncorrelated (fun j hj => (hL j (Finset.mem_range.1 hj)).1) hCross]
  exact Finset.sum_congr rfl fun j hj => (hL j (Finset.mem_range.1 hj)).2

end LevyProbe
