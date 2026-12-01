module

public import Gaussian.MatrixBrownianNoncollisionMoments
public import Gaussian.MatrixBrownianNoncollisionExceptional
public import Gaussian.MatrixBrownianNoncollisionSelection
public import Gaussian.MatrixBrownianNoncollisionExpectation

/-! Convergence of the clipped stopped expectations on vanishing deterministic meshes. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The expected clipped log at the sampled stop differs from its initial expectation by a
quantity tending to zero, for each fixed positive lower clipping threshold. -/
theorem exists_tendsto_matrixBrownianDysonLogStopped_expectation_sub {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (T : ℝ≥0) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hBound : ∀ k, t k (m k) ≤ T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ)
    (R : ℝ) :
    let x (k j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t k j) ω)
    ∃ b ≥ 1, ∀ a ∈ Ioo (0 : ℝ) 1,
      let Good (k : ℕ) (ω : Ω) (j : ℕ) := x k j ω ∈ dysonLogSafeSet n R a
      let L (k j : ℕ) (ω : Ω) := clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (x k j ω))
      Tendsto (fun k => ∫ ω, L k (dysonGridStopIndex (Good k ω) (m k)) ω - L k 0 ω ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro x
  have hPre (ij : Fin n × Fin n) := (hB ij).toIsPreBrownianReal
  obtain ⟨F, hF, hFrame⟩ := exists_measurable_orthogonalConjugation_ascending n
  obtain ⟨b, hb, hExpansion⟩ := lintegral_abs_matrixBrownianDysonLogRemainder_stopped_good_le
    hPre hInd H₀ (R := R) hFrame
  refine ⟨b, hb, ?_⟩
  intro a ha Good L
  let K := dysonLogSafeSet n R a
  have hK : IsCompact K := isCompact_dysonLogSafeSet n R a
  obtain ⟨g, hg, hRemainder⟩ := hExpansion ha.1
  obtain ⟨C, hC, hMoments⟩ := exists_matrixBrownianDysonLogStoppedPrediction_grid_moments
    hB hInd H₀ hF hK (fun x hx => strictMono_ascendingGOEEigenvalue_of_mem_dysonLogSafeSet ha.1 hx) hg T
  let lo := (2 : ℝ)⁻¹ * Real.log (a/2)
  let hi := (2 : ℝ)⁻¹ * Real.log b
  let M₀ := |lo| + |hi|
  let M := 2 * M₀
  let clip (u : UpperEntries n) := clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue u)
  have hClip : Measurable clip := ((continuous_clippedDysonLogVandermonde (half_pos ha.1)).comp
    (continuous_ascendingGOEEigenvalues n)).measurable
  have hAB : a/2 ≤ b := (by linarith [ha.2] : a/2 ≤ 1).trans hb
  have hClipB (u : UpperEntries n) : |clip u| ≤ M₀ := by
    have hu := clippedDysonLogVandermonde_bounds (half_pos ha.1) hAB (ascendingGOEEigenvalue u)
    have hLo : -M₀ ≤ lo := by
      change -(|lo| + |hi|) ≤ lo
      exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg hi))).trans (neg_abs_le lo)
    have hHi : hi ≤ M₀ := by
      change hi ≤ |lo| + |hi|
      exact (le_abs_self hi).trans (le_add_of_nonneg_left (abs_nonneg lo))
    exact abs_le.2 ⟨hLo.trans hu.1, hu.2.trans hHi⟩
  let Z (k : ℕ) (ω : Ω) := L k (dysonGridStopIndex (Good k ω) (m k)) ω - L k 0 ω
  have hZi (k : ℕ) : Integrable (Z k) P := by
    have hStart : AEMeasurable (x k 0) P := measurable_matrixBrownianPastUpper.comp_aemeasurable
      (measurable_fst.comp_aemeasurable
        (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t k 0) 0).aemeasurable)
    have hStop : AEMeasurable (fun ω => x k (dysonGridStopIndex (Good k ω) (m k)) ω) P :=
      aemeasurable_realUpperEntries_matrixBrownian_gridStopped hB hInd H₀ (t k) hK.isClosed.measurableSet (m k)
    refine (Integrable.of_bound (hClip.comp_aemeasurable hStop).aestronglyMeasurable M₀
      (ae_of_all _ fun ω => ?_)).sub
      (Integrable.of_bound (hClip.comp_aemeasurable hStart).aestronglyMeasurable M₀
        (ae_of_all _ fun ω => ?_))
    · rw [Real.norm_eq_abs]
      exact hClipB _
    · rw [Real.norm_eq_abs]
      exact hClipB _
  have hZB (k : ℕ) (ω : Ω) : |Z k ω| ≤ M := by
    unfold Z
    calc
      _ ≤ |L k (dysonGridStopIndex (Good k ω) (m k)) ω| + |L k 0 ω| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (L k (dysonGridStopIndex (Good k ω) (m k)) ω) 0 (L k 0 ω))
      _ ≤ M₀ + M₀ := add_le_add (hClipB _) (hClipB _)
      _ = _ := by change M₀ + M₀ = 2 * M₀; rw [two_mul]
  let V := (T : ℝ) * ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ)
  have hV : 0 ≤ V := by unfold V; positivity
  change Tendsto (fun k => ∫ ω, Z k ω ∂P) atTop (𝓝 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η := ε / (2 * (V+1))
  have hη : 0 < η := by unfold η; positivity
  have hηV : η * V ≤ ε / 2 := by
    have hDen : 0 < 2 * (V+1) := by positivity
    unfold η
    rw [div_mul_eq_mul_div, div_le_iff₀ hDen]
    nlinarith
  obtain ⟨δ, hδ, hLocal⟩ := hRemainder hη
  obtain ⟨A, hA, hASmall, hProb⟩ :=
    exists_measurable_matrixBrownian_smallIncrements_tendsto_measure_compl hB hInd H₀ T t ht m hBound hMesh hδ
  have hSqrt : Tendsto (fun k => Real.sqrt (P.real (A k)ᶜ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      ((Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp hProb)
  have hTail : Tendsto (fun k => M * P.real (A k)ᶜ + Real.sqrt C * Real.sqrt (P.real (A k)ᶜ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds.mul hProb).add (tendsto_const_nhds.mul hSqrt) :
      Tendsto _ atTop (𝓝 (M * 0 + Real.sqrt C * 0)))
  filter_upwards [hTail.eventually_lt_const (half_pos hε)] with k hk
  let inc (j : ℕ) (ω : Ω) := realUpperEntries
    (TauCeti.Probability.matrixBrownian 1 n H₀ B (t k (j+1)) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B (t k j) ω)
  let Y (ω : Ω) := ∑ j ∈ Finset.range (m k), dysonGridActive (Good k ω) j *
    matrixBrownianDysonLogPredictedIncrement B H₀ (t k j) (t k (j+1)-t k j) F g ω
  let S (ω : Ω) := ∑ j ∈ Finset.range (m k), ‖inc j ω‖^2
  have hS (ω : Ω) : 0 ≤ S ω := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSi : Integrable S P := integrable_finsetSum _ fun j _ =>
    (integrable_and_integral_sq_norm_matrixBrownian_sub_le hPre hInd H₀ (ht k (Nat.le_succ j))).1
  have hSB : (∫ ω, S ω ∂P) ≤ V :=
    (integral_sum_sq_norm_matrixBrownian_grid_le hPre hInd H₀ (t k) (ht k) (m k)).trans (by
      unfold V
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sub_le_self _ (t k 0).2).trans (hBound k))
  have hY : MemLp Y 2 P ∧ (∫ ω, Y ω ∂P) = 0 ∧ (∫ ω, (Y ω)^2 ∂P) ≤ C :=
    hMoments (t k) (ht k) (m k) (hBound k)
  have hPoint (ω : Ω) (hω : ω ∈ A k) : |Z k ω - Y ω| ≤ η * S ω :=
    (hLocal (t k) (ht k) (m k)).1 ω (hASmall k ω hω)
  have hErr := abs_integral_stopped_grid_le_of_small_remainder (hZi k) hY.1 hSi hY.2.1
    (hA k) (hZB k) hPoint hS hη.le
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ η * V + M * P.real (A k)ᶜ + Real.sqrt C * Real.sqrt (P.real (A k)ᶜ) :=
      hErr.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSB hη.le) (le_refl _))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hY.2.2) (Real.sqrt_nonneg _)))
    _ < ε := by linarith

end LevyProbe
