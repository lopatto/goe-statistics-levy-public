module

public import Gaussian.MatrixBrownianRankIntervalLaw
public import Gaussian.MatrixBrownianRankPartitionLimit

/-! Additivity of the mean-square rank endpoints across consecutive positive-time intervals. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

private theorem dist_time_step {t : ℕ → ℝ≥0} (ht : Monotone t) (j : ℕ) :
    dist (t j) (t (j+1)) = (↑(t (j+1)-t j : ℝ≥0) : ℝ) := by
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ j)))),
    neg_sub, NNReal.coe_sub (ht (Nat.le_succ j))]

private theorem matrixBrownianRankBlockTime_step (t : ℕ → ℝ≥0) (ht : Monotone t) (k j : ℕ) :
    matrixBrownianRankBlockTime t k (j+1) - matrixBrownianRankBlockTime t k j =
      (t (j/(2:ℕ)^k+1) - t (j/(2:ℕ)^k)) / (2:ℝ≥0)^k := by
  let a := j / 2^k
  let b := j % 2^k
  have hb : b < 2^k := Nat.mod_lt _ (by positivity)
  have hj : j = b + 2^k * a := (Nat.mod_add_div j (2^k)).symm
  have hj' : j+1 = (b+1)+2^k*a := (congrArg (·+1) hj).trans (by ac_rfl)
  have h₀ := (congrArg (matrixBrownianRankBlockTime t k) hj).trans
    (matrixBrownianRankBlockTime_apply t ht k a b hb.le)
  have h₁ := (congrArg (matrixBrownianRankBlockTime t k) hj').trans
    (matrixBrownianRankBlockTime_apply t ht k a (b+1) (Nat.succ_le_of_lt hb))
  rw [h₀, h₁, matrixBrownianShiftedDyadicTime, matrixBrownianShiftedDyadicTime,
    add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step _ hb]

private theorem tendsto_dyadic_width (T : ℝ≥0) :
    Tendsto (fun k : ℕ => (T : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using h.const_mul (T : ℝ)

/-- `universalityperturbation2`: adjoining two consecutive positive-time intervals adds their
rank-noise endpoints in `L²`. The proof compares the two independently refined intervals
with the uniform dyadic grid on their union. -/
theorem matrixBrownianRankEndpointL2_add {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω v => B ij v ω) P)
    (x₀ : UpperEntries n) (i : Fin n) {s : ℝ≥0} (hs : 0 < s) (U V : ℝ≥0) :
    matrixBrownianRankEndpointL2 hB hInd x₀ hs (U+V) i =
      matrixBrownianRankEndpointL2 hB hInd x₀ hs U i +
      matrixBrownianRankEndpointL2 hB hInd x₀ (hs.trans_le (le_self_add (b:=U))) V i := by
  let H₀ := (symmetricFill x₀).map Complex.ofReal
  let z (a : ℕ) := s + (if a=0 then (0:ℝ≥0) else if a=1 then U else U+V)
  have hz : Monotone z := by
    apply monotone_nat_of_le_succ
    intro a
    rcases a with _ | _ | a <;> simp [z]
  let q (k : ℕ) := (2:ℕ)^k
  let t (k : ℕ) := matrixBrownianShiftedDyadicTime s (U+V) k
  let w (k : ℕ) := matrixBrownianRankBlockTime z k
  have ht (k : ℕ) : Monotone (t k) := monotone_matrixBrownianShiftedDyadicTime _ _ _
  have hw (k : ℕ) : Monotone (w k) := monotone_matrixBrownianRankBlockTime _ hz _
  have ht₀ (k : ℕ) : t k 0 = s := by simp [t, matrixBrownianShiftedDyadicTime]
  have ht₁ (k : ℕ) : t k (q k) = s+(U+V) := by simp [t, q, matrixBrownianShiftedDyadicTime]
  have hw₀ (k : ℕ) : w k 0 = s := by
    simpa [w, z, matrixBrownianShiftedDyadicTime] using
      matrixBrownianRankBlockTime_apply z hz k 0 0 (Nat.zero_le _)
  have hw₁ (k : ℕ) : w k (2*q k) = s+(U+V) := by
    simpa [w, z, q, mul_comm (2:ℕ), matrixBrownianShiftedDyadicTime] using
      matrixBrownianRankBlockTime_apply z hz k 2 0 (Nat.zero_le _)
  have hMt (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < q k, dist (t k j) (t k (j+1)) < δ := by
    filter_upwards [(tendsto_dyadic_width (U+V)).eventually_lt_const hδ] with k hk
    intro j hj
    rw [dist_time_step (ht k)]
    change (↑(s + matrixBrownianDyadicTime (U+V) k (j+1) -
      (s + matrixBrownianDyadicTime (U+V) k j) : ℝ≥0) : ℝ) < δ
    rw [add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step _ hj]
    exact hk
  have hZw (a : ℕ) : z (a+1)-z a ≤ U+V := by
    have hLeft : s ≤ z a := le_self_add
    have hRight : z (a+1) ≤ s+(U+V) := by
      unfold z
      gcongr
      split_ifs <;> simp
    exact (tsub_le_tsub hRight hLeft).trans_eq (add_tsub_cancel_left _ _)
  have hMw (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < 2 * q k, dist (w k j) (w k (j+1)) < δ := by
    filter_upwards [(tendsto_dyadic_width (U+V)).eventually_lt_const hδ] with k hk
    intro j _
    rw [dist_time_step (hw k)]
    change (↑(matrixBrownianRankBlockTime z k (j+1) - matrixBrownianRankBlockTime z k j : ℝ≥0) : ℝ) < δ
    rw [matrixBrownianRankBlockTime_step z hz]
    refine lt_of_le_of_lt ?_ hk
    exact_mod_cast div_le_div_of_nonneg_right (hZw (j/2^k)) (by positivity : 0 ≤ (2:ℝ≥0)^k)
  have hGrid := tendsto_integral_sq_matrixBrownianRankGridSums_sub hB hInd x₀ i hs t w q (fun k => 2*q k)
    ht hw (fun k => (ht₀ k).trans (hw₀ k).symm) (fun k => (ht₁ k).trans (hw₁ k).symm)
    (fun k => (ht₀ k).ge) (T:=s+(U+V)) (fun k => (ht₁ k).le) hMt hMw
  let F (k : ℕ) (ω : Ω) := matrixBrownianRankDyadicSum B H₀ s (U+V) k ω i
  let A (k : ℕ) (ω : Ω) := matrixBrownianRankDyadicSum B H₀ s U k ω i
  let C (k : ℕ) (ω : Ω) := matrixBrownianRankDyadicSum B H₀ (s+U) V k ω i
  have hBlock (k a j : ℕ) (hj : j ≤ q k) :
      w k (j + (q k)*a) = matrixBrownianShiftedDyadicTime (z a) (z (a+1)-z a) k j :=
    matrixBrownianRankBlockTime_apply z hz k a j hj
  have hz₀ : z 0 = s := by simp [z]
  have hz₁ : z 1 = s+U := by simp [z]
  have hz₂ : z 2 = (s+U)+V := by simp [z, add_assoc]
  have hD₀ : z 1-z 0 = U := by rw [hz₁, hz₀, add_tsub_cancel_left]
  have hD₁ : z 2-z 1 = V := by rw [hz₂, hz₁, add_tsub_cancel_left]
  have hFirst (k j : ℕ) (hj : j ≤ q k) : w k j = matrixBrownianShiftedDyadicTime s U k j := by
    have h := hBlock k 0 j hj
    change w k (j + (q k)*0) = matrixBrownianShiftedDyadicTime (z 0) (z 1-z 0) k j at h
    rw [hD₀, hz₀, mul_zero, add_zero] at h
    exact h
  have hSecond (k j : ℕ) (hj : j ≤ q k) : w k (q k+j) = matrixBrownianShiftedDyadicTime (s+U) V k j := by
    have h := hBlock k 1 j hj
    change w k (j + (q k)*1) = matrixBrownianShiftedDyadicTime (z 1) (z 2-z 1) k j at h
    rw [hD₁, hz₁, mul_one, Nat.add_comm j (q k)] at h
    exact h
  have hSplit (k : ℕ) (ω : Ω) : matrixBrownianRankGridSum B H₀ (w k) (2*q k) ω i = A k ω+C k ω := by
    unfold matrixBrownianRankGridSum
    rw [two_mul, Finset.sum_range_add]
    unfold A C matrixBrownianRankDyadicSum matrixBrownianDyadicLinearSum
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [hFirst k j hj'.le, hFirst k (j+1) (Nat.succ_le_of_lt hj')]
      rfl
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [Nat.add_assoc, hSecond k j hj'.le, hSecond k (j+1) (Nat.succ_le_of_lt hj')]
      rfl
  let hsU : 0 < s+U := hs.trans_le le_self_add
  let mF (k : ℕ) : MemLp (F k) 2 P := memLp_matrixBrownianRankDyadicSum hB hInd x₀ hs (U+V) k i
  let mA (k : ℕ) : MemLp (A k) 2 P := memLp_matrixBrownianRankDyadicSum hB hInd x₀ hs U k i
  let mC (k : ℕ) : MemLp (C k) 2 P := memLp_matrixBrownianRankDyadicSum hB hInd x₀ hsU V k i
  let Δ (k : ℕ) := (mF k).toLp (F k) - ((mA k).toLp (A k) + (mC k).toLp (C k))
  let D := matrixBrownianRankEndpointL2 hB hInd x₀ hs (U+V) i -
    (matrixBrownianRankEndpointL2 hB hInd x₀ hs U i + matrixBrownianRankEndpointL2 hB hInd x₀ hsU V i)
  have hLim : Tendsto Δ atTop (𝓝 D) :=
    (tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ hs (U+V) i).sub
      ((tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ hs U i).add
        (tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ hsU V i))
  have hSq (k : ℕ) : ‖Δ k‖^2 = ∫ ω, (matrixBrownianRankGridSum B H₀ (t k) (q k) ω i -
      matrixBrownianRankGridSum B H₀ (w k) (2*q k) ω i)^2 ∂P := by
    unfold Δ
    rw [← (mA k).toLp_add (mC k), ← (mF k).toLp_sub _, norm_toLp_two_sq_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hSplit, Pi.sub_apply, Pi.add_apply]
    rfl
  have hZero : ‖D‖^2 = 0 := tendsto_nhds_unique (hLim.norm.pow 2)
    (hGrid.congr' (Eventually.of_forall fun k => (hSq k).symm))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hZero))

end LevyProbe
