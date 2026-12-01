module

public import Gaussian.MatrixBrownianDysonGrid
public import Gaussian.MatrixBrownianIncrementNorm

/-! A finite-grid expectation bound for the Taylor remainder on compact simple-spectrum paths. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- A compact collection of simple matrices has a uniform positive lower bound on the absolute
gaps of any fixed ordered eigenvalue. -/
theorem exists_pos_uniform_ascendingGOE_rowGap {n : ℕ} {K : Set (UpperEntries n)}
    (hK : IsCompact K) (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x))
    (i : Fin n) :
    ∃ g > 0, ∀ x ∈ K, ∀ j ≠ i, g ≤ |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j| := by
  let gap (j : {j : Fin n // j ≠ i}) (x : UpperEntries n) :=
    |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j.val|
  let G := (⋃ j, gap j '' K) ∪ {1}
  have hGapCont (j : {j : Fin n // j ≠ i}) : Continuous (gap j) :=
    (((continuous_apply i).comp (continuous_ascendingGOEEigenvalues n)).sub
      ((continuous_apply j.val).comp (continuous_ascendingGOEEigenvalues n))).abs
  have hG : IsCompact G :=
    (isCompact_iUnion fun j => hK.image (hGapCont j)).union isCompact_singleton
  have hNonempty : G.Nonempty := ⟨1, Or.inr rfl⟩
  obtain ⟨g, hg, hmin⟩ := hG.exists_isMinOn hNonempty continuous_id.continuousOn
  have hgPos : 0 < g := by
    rcases hg with hg | hg
    · obtain ⟨j, x, hx, rfl⟩ := Set.mem_iUnion.1 hg
      exact abs_pos.mpr (sub_ne_zero.mpr fun he => j.property (((hSimple x hx).injective he).symm))
    · have he : g = 1 := hg
      rw [he]
      exact zero_lt_one
  refine ⟨g, hgPos, fun x hx j hj => ?_⟩
  exact hmin (Or.inl (Set.mem_iUnion.2 ⟨⟨j, hj⟩, x, hx, rfl⟩))

/-- For every ε > 0, on grid paths with left endpoints in the prescribed compact simple region
and small increments, the absolute cumulative Taylor remainder has expectation at most
ε times the elapsed time times the sum of the unit GOE variances. -/
theorem lintegral_abs_matrixBrownianDysonTaylorRemainder_good_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {K : Set (UpperEntries n)} (hK : IsCompact K)
    (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x))
    {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ}
    (hFrame : ∀ x, orthogonalConjugation (F x) (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    {g : ℝ} (i : Fin n)
    (hGap : ∀ x ∈ K, ∀ j ≠ i, g ≤ |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m : ℕ,
      let x (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
      let I (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t (j+1)) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
      let d (j : ℕ) := t (j+1) - t j
      let R (j : ℕ) (ω : Ω) :=
        ascendingGOEEigenvalue (x (j+1) ω) i - ascendingGOEEigenvalue (x j ω) i -
        symmetricFill ((orthogonalConjugation (F (x j ω))).symm (I j ω)) i i -
        (d j : ℝ) * dysonRepulsion (ascendingGOEEigenvalue (x j ω)) i -
        matrixBrownianDysonQuadraticIncrement B H₀ (t j) (d j) F g i ω
      let A : Set Ω := {ω | ∀ j < m, x j ω ∈ K ∧ ‖I j ω‖ < δ}
      (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |∑ j ∈ Finset.range m, R j ω|) ω ∂P) ≤
        ENNReal.ofReal (ε * (((t m : ℝ) - (t 0 : ℝ)) *
          ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ))) := by
  classical
  obtain ⟨δ, hδ, hLocal⟩ := matrixBrownianDysonIncrement_localExpansion hK hSimple hFrame i hGap hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht m x I d R A
  have hTime (j : ℕ) : t j + d j = t (j+1) := add_tsub_cancel_of_le (ht (Nat.le_succ j))
  have hOne (j : ℕ) (ω : Ω) (hx : x j ω ∈ K) (hI : ‖I j ω‖ < δ) :
      |R j ω| ≤ ε * ‖I j ω‖^2 := by
    simpa only [hTime] using hLocal B H₀ (t j) (d j) ω hx (by simpa only [hTime])
  let S (ω : Ω) := ∑ j ∈ Finset.range m, ‖I j ω‖^2
  have hS : Integrable S P := integrable_finsetSum _ fun j _ =>
    (integrable_and_integral_sq_norm_matrixBrownian_sub_le hB hInd H₀ (ht (Nat.le_succ j))).1
  have hSnn (ω : Ω) : 0 ≤ S ω := Finset.sum_nonneg fun j _ => sq_nonneg ‖I j ω‖
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (ε * S ω) ∂P := by
      apply lintegral_mono
      intro ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h]
        have hGood : ∀ j < m, x j ω ∈ K ∧ ‖I j ω‖ < δ := h
        apply ENNReal.ofReal_le_ofReal
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        unfold S
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj =>
          hOne j ω (hGood j (Finset.mem_range.1 hj)).1 (hGood j (Finset.mem_range.1 hj)).2
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    _ = ENNReal.ofReal (ε * ∫ ω, S ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hS.const_mul ε)
        (ae_of_all _ fun ω => mul_nonneg hε.le (hSnn ω)), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (integral_sum_sq_norm_matrixBrownian_grid_le hB hInd H₀ t ht m) hε.le)

/-- On every bounded deterministic mesh family whose maximal step tends to zero, the actual
upper-coordinate matrix increments are eventually uniformly small, almost surely. -/
theorem ae_eventually_small_matrixBrownian_grid_increments {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (T : ℝ≥0)
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ k, Monotone (t k)) (m : ℕ → ℕ)
    (hBound : ∀ k, t k (m k) ≤ T)
    (hMesh : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, ∀ j < m k, ((t k (j+1) - t k j : ℝ≥0) : ℝ) < δ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ j < m k,
      ‖realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t k (j+1)) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B (t k j) ω)‖ < ε := by
  have hProjection : Continuous (realUpperEntries (n := n)) := by
    apply continuous_pi
    intro q
    exact Complex.continuous_re.comp
      ((continuous_apply q.val.2).comp (continuous_apply q.val.1))
  filter_upwards [TauCeti.Probability.ae_continuous_matrixBrownian
    (β := 1) (H₀ := H₀) hB] with ω hω
  let X (u : ℝ≥0) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
  have hX : Continuous X := hProjection.comp hω
  have hUC : UniformContinuousOn X (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hModulus⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  filter_upwards [hMesh δ hδ] with k hk
  intro j hj
  have hStep : t k j ≤ t k (j+1) := ht k (Nat.le_succ j)
  have hRight : t k (j+1) ∈ Icc 0 T := ⟨zero_le, (ht k hj).trans (hBound k)⟩
  have hLeft : t k j ∈ Icc 0 T := ⟨zero_le, hStep.trans hRight.2⟩
  have hDistance : dist (t k (j+1)) (t k j) < δ := by
    have hStepReal : (t k j : ℝ) ≤ (t k (j+1) : ℝ) := hStep
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hStepReal), ← NNReal.coe_sub hStep]
    exact hk j hj
  have hSmall := hModulus _ hRight _ hLeft hDistance
  rw [dist_eq_norm] at hSmall
  have hInc : realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t k (j+1)) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B (t k j) ω) =
      X (t k (j+1)) - X (t k j) := by
    funext q
    exact Complex.sub_re _ _
  rwa [hInc]

end LevyProbe
