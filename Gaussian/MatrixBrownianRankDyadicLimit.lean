module

public import Gaussian.MatrixBrownianRankModulus
public import Gaussian.MatrixBrownianDyadicLimit

/-! Existence of the positive-time `L²` endpoint for actual rank observations. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: for the actual matrix Brownian path, each rank
trace sum on shifted dyadic grids has an `L²` limit on every compact
positive-time interval. -/
theorem exists_matrixBrownianRankDyadicL2Limit {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    (i : Fin n) {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let A (k j : ℕ) (p : MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k j)) :=
      matrixBrownianRankTestAt le_rfl i p
    ∃ (hMem : ∀ k, MemLp (matrixBrownianDyadicLinearSum B H₀ s T k (A k)) 2 P)
      (Y : Lp ℝ 2 P),
      Tendsto (fun k => (hMem k).toLp (matrixBrownianDyadicLinearSum B H₀ s T k (A k))) atTop (𝓝 Y) := by
  intro H₀ A
  let Q (t : ℝ≥0) (ω : Ω) := ascendingGOERankTest i
    (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω))
  let mesh (k : ℕ) := (T : ℝ)/(2:ℝ)^k
  have hMesh : Tendsto mesh atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa only [mesh, inv_pow, ← div_eq_mul_inv, mul_zero] using h.const_mul (T : ℝ)
  obtain ⟨e, he, hMod⟩ := exists_tendsto_matrixBrownianRankTest_errorBound hB hInd x₀ i
    (T := s + T) hs hMesh
  have hMeas (k j : ℕ) : Measurable (A k j) := measurable_matrixBrownianRankTestAt le_rfl i
  have hNorm (k j : ℕ) (p : MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k j)) :
      ‖A k j p‖ ≤ (1 : ℝ) := (norm_matrixBrownianRankTestAt le_rfl i p).le
  refine exists_matrixBrownianDyadicLinearSum_L2_limit_of_modulus hB hInd H₀ s T
    (A := A) hMeas (C := 1) zero_le_one hNorm he ?_
  dsimp only
  intro k d j hj
  let u := matrixBrownianShiftedDyadicTime s T k (j/2^d)
  let v := matrixBrownianShiftedDyadicTime s T (k+d) j
  let past (ω : Ω) (q : Iic v) := TauCeti.Probability.matrixBrownian 1 n H₀ B q ω
  have huv : u ≤ v := matrixBrownianShiftedDyadicTime_coarse_le s T k d j
  have hUpper : v ≤ s+T := by
    calc
      v ≤ matrixBrownianShiftedDyadicTime s T (k+d) (2^(k+d)) :=
        monotone_matrixBrownianShiftedDyadicTime s T (k+d) hj.le
      _ = _ := congrArg (s + ·) (matrixBrownianDyadicTime_last T (k+d))
  have hu₀ : u ∈ Icc s (s+T) := ⟨le_self_add, huv.trans hUpper⟩
  have hv₀ : v ∈ Icc s (s+T) := ⟨le_self_add, hUpper⟩
  have hDis : dist u v ≤ mesh k := by
    have hsub : v - u ≤ T/(2:ℝ≥0)^k := by
      change s + matrixBrownianDyadicTime T (k+d) j -
        (s + matrixBrownianDyadicTime T k (j/2^d)) ≤ _
      rw [add_tsub_add_eq_tsub_left]
      exact matrixBrownianDyadicTime_sub_coarse_le T k d j
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast huv)), neg_sub, ← NNReal.coe_sub huv]
    change (↑(v-u) : ℝ) ≤ (T:ℝ)/(2:ℝ)^k
    exact_mod_cast hsub
  have hLeft (ω : Ω) : matrixBrownianDyadicRefinedTest s T k d (A k) j (past ω) = Q u ω :=
    matrixBrownianDyadicRefinedTest_state B H₀ s T k d j (ascendingGOERankTest i) ω
  have hRight (ω : Ω) : A (k+d) j (past ω) = Q v ω := rfl
  change (∫ ω, ‖matrixBrownianDyadicRefinedTest s T k d (A k) j (past ω) -
      A (k+d) j (past ω)‖^2 ∂P) ≤ e k
  simp only [hLeft, hRight]
  exact hMod k u hu₀ v hv₀ hDis

end LevyProbe
