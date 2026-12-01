module

public import Gaussian.MatrixBrownianRankIntervalLaw
public import Gaussian.MatrixBrownianDysonRemainder
public import Gaussian.MatrixBrownianDysonQuadraticLimit
import Gaussian.DysonTimePartitionIntegral
import Gaussian.MatrixBrownianRemainderLimit

/-! Identifying the eigenvalue increments with the actual positive-time rank endpoints. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal Topology RealInnerProductSpace

namespace LevyProbe

/-- The actual real upper coordinates of the positive-time shifted matrix process. -/
def matrixBrownianShiftedUpper {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (x₀ : UpperEntries n) (s : ℝ≥0) (t : ℝ) (ω : Ω) : UpperEntries n :=
  realUpperEntries (TauCeti.Probability.matrixBrownian 1 n ((symmetricFill x₀).map Complex.ofReal)
    B (s + t.toNNReal) ω)

/-- The eigenvalues along the shifted process in ascending order. -/
def matrixBrownianShiftedEigenvalues {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (x₀ : UpperEntries n) (s : ℝ≥0) (t : ℝ) (ω : Ω) : Fin n → ℝ :=
  ascendingGOEEigenvalue (matrixBrownianShiftedUpper B x₀ s t ω)

/-- The actual shifted upper-coordinate paths are almost surely continuous. -/
theorem ae_continuous_matrixBrownianShiftedUpper {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (x₀ : UpperEntries n) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixBrownianShiftedUpper B x₀ s t ω) := by
  have hUpper : Continuous (realUpperEntries (n:=n)) :=
    continuous_pi fun q => Complex.continuous_re.comp
      ((continuous_apply q.val.2).comp (continuous_apply q.val.1))
  filter_upwards [TauCeti.Probability.ae_continuous_matrixBrownian (β:=1)
    (H₀:=(symmetricFill x₀).map Complex.ofReal) hB] with ω hω
  exact hUpper.comp (hω.comp (continuous_const.add continuous_real_toNNReal))

/-- `universalityperturbation2`: on each compact simple-spectrum region, the eigenvalue
increment at a deterministic time equals its mean-square rank noise plus its integrated
reciprocal-gap drift on every path staying in that region, almost surely. -/
theorem ae_eq_matrixBrownianShiftedEigenvalue_rankEndpoint_of_mem_compact {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (i : Fin n) {K : Set (UpperEntries n)} (hK : IsCompact K)
    (hSimple : ∀ a ∈ K, StrictMono (ascendingGOEEigenvalue a)) :
    ∀ᵐ ω ∂P, (∀ v ∈ Icc (0:ℝ) (T:ℝ), matrixBrownianShiftedUpper B x₀ s v ω ∈ K) →
      matrixBrownianShiftedEigenvalues B x₀ s T ω i - matrixBrownianShiftedEigenvalues B x₀ s 0 ω i =
        matrixBrownianRankEndpointL2 hB hInd x₀ hs T i ω +
          ∫ v in (0:ℝ)..(T:ℝ), dysonRepulsion (matrixBrownianShiftedEigenvalues B x₀ s v ω) i := by
  let H₀ := (symmetricFill x₀).map Complex.ofReal
  let x := matrixBrownianShiftedUpper B x₀ s
  let eigenvalues := matrixBrownianShiftedEigenvalues B x₀ s
  let d (v : ℝ) (ω : Ω) := dysonRepulsion (eigenvalues v ω) i
  let F := ascendingGOEFrame n
  have hF : Measurable F := measurable_ascendingGOEFrame n
  have hFrame (z : UpperEntries n) : orthogonalConjugation (F z)
      (diagonalEntries (ascendingGOEEigenvalue z)) = z :=
    (exists_measurable_orthogonalConjugation_ascending n).choose_spec.2 z
  obtain ⟨g, hg, hGap⟩ := exists_pos_uniform_ascendingGOE_rowGap hK hSimple i
  let m (k : ℕ) := (2:ℕ)^k
  let t (k : ℕ) := matrixBrownianShiftedDyadicTime s T k
  let u (k j : ℕ) : ℝ := matrixBrownianDyadicTime T k j
  let y (v : ℝ≥0) (ω : Ω) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
  let inc (k j : ℕ) (ω : Ω) := realUpperEntries (y (t k (j+1)) ω - y (t k j) ω)
  let A (k : ℕ) (ω : Ω) := matrixBrownianRankDyadicSum B H₀ s T k ω i
  let Q (k : ℕ) := matrixBrownianDysonQuadraticDyadicSum B H₀ s T k F g i
  let D (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (m k), (u k (j+1) - u k j) * d (u k j) ω
  let S (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (m k), ‖inc k j ω‖^2
  let L (ω : Ω) := matrixBrownianRankEndpointL2 hB hInd x₀ hs T i ω
  have hT : (0:ℝ) ≤ (T:ℝ) := T.property
  have ht (k : ℕ) : Monotone (t k) := monotone_matrixBrownianShiftedDyadicTime s T k
  have hu (k : ℕ) : Monotone (u k) := fun _ _ h => NNReal.coe_le_coe.2 (monotone_matrixBrownianDyadicTime T k h)
  have hu₀ (k : ℕ) : u k 0 = 0 := by simp [u]
  have hu₁ (k : ℕ) : u k (m k) = T := by simp [u,m]
  have htu (k j : ℕ) : (t k j : ℝ) = (s:ℝ) + u k j := rfl
  have hNode (k j : ℕ) : x (u k j) = fun ω => realUpperEntries (y (t k j) ω) := by
    funext ω
    simp [x, matrixBrownianShiftedUpper, u, y, t, H₀, matrixBrownianShiftedDyadicTime]
  have hInc (k j : ℕ) (ω : Ω) : inc k j ω = x (u k (j+1)) ω - x (u k j) ω := by
    funext q
    simp only [hNode, inc, Pi.sub_apply, realUpperEntries, Matrix.sub_apply, Complex.sub_re]
  have hMemU (k j : ℕ) (hj : j ≤ m k) : u k j ∈ Icc (0:ℝ) (T:ℝ) :=
    ⟨(hu₀ k).symm.trans_le (hu k (Nat.zero_le j)), (hu k hj).trans_eq (hu₁ k)⟩
  have hWidth (k j : ℕ) : (↑(t k (j+1) - t k j : ℝ≥0) : ℝ) = u k (j+1) - u k j := by
    rw [NNReal.coe_sub (ht k (Nat.le_succ j)), htu, htu, add_sub_add_left_eq_sub]
  have hMesh (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < m k, u k (j+1)-u k j < δ := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    have hLim : Tendsto (fun k => (T:ℝ)/(2:ℝ)^k) atTop (𝓝 0) := by
      simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using h.const_mul (T:ℝ)
    filter_upwards [hLim.eventually_lt_const hδ] with k hk
    intro j hj
    rw [← NNReal.coe_sub (monotone_matrixBrownianDyadicTime T k (Nat.le_succ j)),
      matrixBrownianDyadicTime_step T hj]
    exact hk
  have hA : TendstoInMeasure P A atTop L :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ hs T i)).congr_left
      (fun k => (memLp_matrixBrownianRankDyadicSum hB hInd x₀ hs T k i).coeFn_toLp)
  obtain ⟨φ, hφ, hAφ⟩ := hA.exists_seq_tendsto_ae
  have hQ := tendstoInMeasure_matrixBrownianDysonQuadraticDyadicSum hB hInd H₀ s T hF hg i
  obtain ⟨ψ, hψ, hQψ⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  let seq := φ ∘ ψ
  have hseq : Tendsto seq atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hAseq : ∀ᵐ ω ∂P, Tendsto (fun k => A (seq k) ω) atTop (𝓝 (L ω)) :=
    hAφ.mono fun _ h => h.comp hψ.tendsto_atTop
  have hQseq : ∀ᵐ ω ∂P, Tendsto (fun k => Q (seq k) ω) atTop (𝓝 0) := hQψ
  have hPre (ij : Fin n × Fin n) := (hB ij).toIsPreBrownianReal
  have hSi (k : ℕ) : Integrable (S k) P := integrable_finsetSum _ fun j _ =>
    (integrable_and_integral_sq_norm_matrixBrownian_sub_le hPre hInd H₀ (ht k (Nat.le_succ j))).1
  have hSBound (k : ℕ) : (∫ ω, S k ω ∂P) ≤ (T:ℝ) * ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ) := by
    have h := integral_sum_sq_norm_matrixBrownian_grid_le hPre hInd H₀ (t k) (ht k) (m k)
    rw [htu, htu, hu₁, hu₀, add_sub_add_left_eq_sub, sub_zero] at h
    exact h
  have hBudget := ae_exists_frequently_le_of_integral_le (fun k => hSi (seq k))
    (fun k ω => Finset.sum_nonneg fun j _ => sq_nonneg ‖inc (seq k) j ω‖) (fun k => hSBound (seq k))
  filter_upwards [ae_continuous_matrixBrownianShiftedUpper hB x₀ s, hAseq, hQseq, hBudget] with ω hc hAw hQw hBw
  intro hGood
  have hEigenContinuous : Continuous (fun v => eigenvalues v ω) := (continuous_ascendingGOEEigenvalues n).comp hc
  have hd : ContinuousOn (fun v => d v ω) (Icc (0:ℝ) (T:ℝ)) := by
    unfold d dysonRepulsion
    apply ContinuousOn.const_mul _ _
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hi : Continuous (fun v => eigenvalues v ω i) := (continuous_apply i).comp hEigenContinuous
    have hj' : Continuous (fun v => eigenvalues v ω j) := (continuous_apply j).comp hEigenContinuous
    exact (hi.sub hj').continuousOn.inv₀ fun v hv => sub_ne_zero.mpr
      (fun he => (Finset.ne_of_mem_erase hj).symm ((hSimple _ (hGood v hv)).injective he))
  have hD := tendsto_leftSum_intervalIntegral_of_continuousOn hT hd u m hu hu₀ hu₁ hMesh
  let R (k : ℕ) := eigenvalues T ω i - eigenvalues 0 ω i - A k ω - D k ω - Q k ω
  let Rlim := eigenvalues T ω i - eigenvalues 0 ω i - L ω - ∫ v in (0:ℝ)..(T:ℝ), d v ω
  have hRlim : Tendsto (fun k => R (seq k)) atTop (𝓝 Rlim) := by
    simpa only [R, Rlim, D, Function.comp_def, sub_zero] using
      ((tendsto_const_nhds.sub hAw).sub (hD.comp hseq)).sub hQw
  have hRsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, |R (seq k)| ≤ ε * S (seq k) ω := by
    obtain ⟨δ, hδ, hTaylor⟩ := matrixBrownianDysonIncrement_localExpansion hK hSimple hFrame i hGap hε
    have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc (0:ℝ) (T:ℝ)))
    obtain ⟨η, hη, hClose⟩ := Metric.uniformContinuousOn_iff.1 hUC δ hδ
    filter_upwards [hseq.eventually (hMesh η hη)] with k hk
    let l := seq k
    let a (j : ℕ) := matrixBrownianRankIncrement B H₀ (t l j) (t l (j+1)) ω i
    let c (j : ℕ) := matrixBrownianDysonQuadraticIncrement B H₀ (t l j) (t l (j+1)-t l j) F g i ω
    have hStep (j : ℕ) (hj : j < m l) :
        |eigenvalues (u l (j+1)) ω i - eigenvalues (u l j) ω i - a j -
          (u l (j+1)-u l j) * d (u l j) ω - c j| ≤ ε * ‖inc l j ω‖^2 := by
      have huj : u l j ∈ Icc (0:ℝ) (T:ℝ) := hMemU l j hj.le
      have huj' : u l (j+1) ∈ Icc (0:ℝ) (T:ℝ) := hMemU l (j+1) (Nat.succ_le_of_lt hj)
      have hdist : dist (u l (j+1)) (u l j) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu l (Nat.le_succ j)))]
        exact hk j hj
      have hSmall : ‖inc l j ω‖ < δ := by
        rw [hInc, ← dist_eq_norm]
        exact hClose _ huj' _ huj hdist
      have hTime : t l j + (t l (j+1)-t l j) = t l (j+1) := add_tsub_cancel_of_le (ht l (Nat.le_succ j))
      have hDiag : a j = symmetricFill ((orthogonalConjugation (F (x (u l j) ω))).symm (inc l j ω)) i i := by
        unfold a matrixBrownianRankIncrement matrixBrownianLinearIncrement matrixBrownianRankTestAt
        rw [hTime, hNode]
        exact inner_ascendingGOERankTest_eq_chosenDiagonal i _ _
      have hExp := hTaylor B H₀ (t l j) (t l (j+1)-t l j) ω
      dsimp only at hExp
      rw [hTime] at hExp
      have hLocalGood : realUpperEntries (y (t l j) ω) ∈ K := by
        have h := hGood (u l j) huj
        change x (u l j) ω ∈ K at h
        rw [hNode] at h
        exact h
      have hV := hExp hLocalGood hSmall
      change |ascendingGOEEigenvalue (realUpperEntries (y (t l (j+1)) ω)) i -
        ascendingGOEEigenvalue (realUpperEntries (y (t l j) ω)) i -
        symmetricFill ((orthogonalConjugation (F (realUpperEntries (y (t l j) ω)))).symm (inc l j ω)) i i -
        (↑(t l (j+1)-t l j : ℝ≥0) : ℝ) *
          dysonRepulsion (ascendingGOEEigenvalue (realUpperEntries (y (t l j) ω))) i - c j| ≤
        ε * ‖inc l j ω‖^2 at hV
      rw [hWidth, ← congrFun (hNode l (j+1)) ω, ← congrFun (hNode l j) ω, ← hDiag] at hV
      exact hV
    have hTel := Finset.sum_range_sub (fun j => eigenvalues (u l j) ω i) (m l)
    rw [hu₀, hu₁] at hTel
    change |R l| ≤ ε * S l ω
    have hAEq : A l ω = ∑ j ∈ Finset.range (m l), a j := rfl
    have hQEq : Q l ω = ∑ j ∈ Finset.range (m l), c j := rfl
    rw [show R l = eigenvalues T ω i - eigenvalues 0 ω i - A l ω - D l ω - Q l ω from rfl,
      ← hTel, hAEq, hQEq]
    unfold D S
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hStep j (Finset.mem_range.1 hj))
  obtain ⟨M, hM, hMS⟩ := hBw
  have hZero := eq_zero_of_tendsto_of_eventually_abs_le_mul hM hRlim hRsmall hMS
  change eigenvalues T ω i - eigenvalues 0 ω i - L ω - (∫ v in (0:ℝ)..(T:ℝ), d v ω) = 0 at hZero
  linarith

end LevyProbe
