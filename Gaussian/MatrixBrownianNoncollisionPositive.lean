module

public import Gaussian.MatrixBrownianNoncollisionConvergence
public import Gaussian.MatrixBrownianNoncollisionRandomInitial
import Mathlib.Analysis.SpecificLimits.Basic

/-! Noncollision of the actual real matrix Brownian path from arbitrary deterministic starts. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

private theorem integrable_clippedLog_of_aemeasurable {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → UpperEntries n}
    (hY : AEMeasurable Y P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun ω => clippedDysonLogVandermonde a b (ascendingGOEEigenvalue (Y ω))) P := by
  let lo := (2 : ℝ)⁻¹ * Real.log a
  let hi := (2 : ℝ)⁻¹ * Real.log b
  have hF : Continuous (fun x : UpperEntries n =>
      clippedDysonLogVandermonde a b (ascendingGOEEigenvalue x)) :=
    (continuous_clippedDysonLogVandermonde ha).comp (continuous_ascendingGOEEigenvalues n)
  refine Integrable.of_bound (hF.measurable.comp_aemeasurable hY).aestronglyMeasurable (|lo| + |hi|)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hL := clippedDysonLogVandermonde_bounds ha hab (ascendingGOEEigenvalue (Y ω))
  exact ⟨((neg_le_neg (le_add_of_nonneg_right (abs_nonneg hi))).trans (neg_abs_le lo)).trans hL.1,
    hL.2.trans ((le_abs_self hi).trans (le_add_of_nonneg_left (abs_nonneg lo)))⟩

private theorem ae_strictSpectrum_of_capped_noncollision {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → UpperEntries n}
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) {T : ℝ≥0}
    (hNull : ∀ R : ℕ, P {ω | (∀ u ≤ T, ‖X u ω‖ ≤ (R : ℝ)) ∧
      ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0} = 0) :
    ∀ᵐ ω ∂P, ∀ u ≤ T, StrictMono (ascendingGOEEigenvalue (X u ω)) := by
  let E (R : ℕ) : Set Ω := {ω | (∀ u ≤ T, ‖X u ω‖ ≤ (R : ℝ)) ∧
    ∃ u ≤ T, ascendingGOEVandermondeSq (X u ω) = 0}
  have hExclude : ∀ᵐ ω ∂P, ∀ R : ℕ, ω ∉ E R := ae_all_iff.2 fun R => by
    rw [ae_iff]
    rw [show {ω | ¬ ω ∉ E R} = E R from by ext ω; simp]
    exact hNull R
  filter_upwards [hX, hExclude] with ω hcont hExcludeω
  have hBounded := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
    (continuous_norm.comp hcont).continuousOn
  obtain ⟨b, hb⟩ := hBounded
  obtain ⟨R, hR⟩ := exists_nat_ge b
  have hRBound (u : ℝ≥0) (hu : u ≤ T) : ‖X u ω‖ ≤ (R : ℝ) :=
    (hb (mem_image_of_mem _ ⟨zero_le, hu⟩)).trans hR
  intro u hu
  have hMono : Monotone (ascendingGOEEigenvalue (X u ω)) := by
    rw [← eigVec_ofPair_real_eq_ascendingGOEEigenvalue]
    exact Rigidity.eigAsc_monotone (Rigidity.Herm.isHermitian (Rigidity.Herm.ofPair (X u ω)))
  apply hMono.strictMono_of_injective
  by_contra hinj
  exact hExcludeω R ⟨hRBound, u, hu, dysonVandermondeSq_eq_zero_of_not_injective hinj⟩

/-- On each interval obtained by a positive deterministic shift of a vanishing grid, the actual
real matrix Brownian spectrum is almost surely simple. The matrix at the shifted left endpoint
is the random value of the original process, which is simple almost surely at positive time. -/
theorem ae_matrixBrownian_simpleOn_posShift_of_grid {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let X (u : ℝ≥0) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (s+u) ω)
    ∀ᵐ ω ∂P, ∀ u ≤ T, StrictMono (ascendingGOEEigenvalue (X u ω)) := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro H₀ X
  have hPre (ij : Fin n × Fin n) : IsPreBrownianReal (B ij) P := (hB ij).toIsPreBrownianReal
  have hProjection : Continuous (realUpperEntries (n := n)) := by
    apply continuous_pi
    intro q
    exact Complex.continuous_re.comp
      ((continuous_apply q.val.2).comp (continuous_apply q.val.1))
  have hX : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [TauCeti.Probability.ae_continuous_matrixBrownian (β := 1) (H₀ := H₀) hB]
      with ω hω
    exact hProjection.comp (hω.comp (continuous_const.add continuous_id))
  have hInitialMeas : AEMeasurable (X 0) P := by
    simpa only [X, H₀, add_zero] using (hasLaw_realUpperEntries_matrixBrownian hPre hInd x₀ s).aemeasurable
  have hInitialPos : ∀ᵐ ω ∂P, 0 < ascendingGOEVandermondeSq (X 0 ω) := by
    have hFix := ae_matrixBrownian_strictSpectrum_on_countable_times hPre hInd x₀
      (fun _ : Unit => s) (fun _ => hs)
    filter_upwards [hFix] with ω hω
    exact dysonVandermondeSq_pos (by simpa only [X, H₀, add_zero] using (hω ()).injective)
  let t' (k j : ℕ) := s + t k j
  have ht' (k : ℕ) : Monotone (t' k) := fun i j hij => add_le_add le_rfl (ht k hij)
  have hEnd' (k : ℕ) : t' k (m k) ≤ s+T := by
    change s + t k (m k) ≤ s+T
    rw [hEnd k]
  have hMesh' (δ : ℝ≥0) (hδ : 0 < δ) : ∀ᶠ k in atTop,
      ∀ j < m k, t' k (j+1) - t' k j ≤ δ := by
    simpa only [t', add_tsub_add_eq_tsub_left] using hMesh δ hδ
  apply ae_strictSpectrum_of_capped_noncollision hX
  intro R
  obtain ⟨b, hb, hConv⟩ := exists_tendsto_matrixBrownianDysonLogStopped_expectation_sub
    hB hInd H₀ (s+T) t' m ht' hEnd' hMesh' (R : ℝ)
  have hSelect (a : ℝ) (k : ℕ) : AEMeasurable (fun ω =>
      let Good (j : ℕ) := X (t k j) ω ∈ dysonLogSafeSet n (R : ℝ) a
      X (t k (dysonGridStopIndex Good (m k))) ω) P :=
    aemeasurable_realUpperEntries_matrixBrownian_gridStopped hB hInd H₀ (t' k)
      (isCompact_dysonLogSafeSet n (R : ℝ) a).isClosed.measurableSet (m k)
  apply measure_vandermondeCollision_eq_zero_of_randomStartExpectations hX hInitialMeas hInitialPos hb
    t m ht hStart hEnd hMesh (fun a _ => hSelect a)
  intro a ha
  let Y (k : ℕ) (ω : Ω) :=
    X (t k (dysonGridStopIndex (fun j => X (t k j) ω ∈ dysonLogSafeSet n (R : ℝ) a) (m k))) ω
  let F (x : UpperEntries n) := clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue x)
  have hFStop (k : ℕ) : Integrable (fun ω => F (Y k ω)) P :=
    integrable_clippedLog_of_aemeasurable (hSelect a k) (half_pos ha.1) (by linarith [ha.2])
  have hFStart : Integrable (fun ω => F (X 0 ω)) P :=
    integrable_clippedLog_of_aemeasurable hInitialMeas (half_pos ha.1) (by linarith [ha.2])
  have hC : Tendsto (fun k => ∫ ω, F (Y k ω) - F (X (t k 0) ω) ∂P) atTop (𝓝 0) := hConv a ha
  filter_upwards [hC.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with k hk
  rw [hStart k, integral_sub (hFStop k) hFStart] at hk
  change (∫ ω, F (X 0 ω) ∂P) - 1 ≤ ∫ ω, F (Y k ω) ∂P
  linarith

/-- A countable sequence of positive shifts covers every positive time up to the grid horizon.
This removes the initial simple-spectrum assumption for the actual deterministic-start matrix. -/
theorem ae_matrixBrownian_simpleOn_positive_of_grid {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x₀ : UpperEntries n) (T : ℝ≥0) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hStart : ∀ k, t k 0 = 0) (hEnd : ∀ k, t k (m k) = T)
    (hMesh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ δ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let X (u : ℝ≥0) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
    ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 T, StrictMono (ascendingGOEEigenvalue (X u ω)) := by
  intro H₀ X
  let s (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0)+1)
  have hs (k : ℕ) : 0 < s k := by unfold s; positivity
  have hShift : ∀ᵐ ω ∂P, ∀ k, ∀ u ≤ T, StrictMono (ascendingGOEEigenvalue (X (s k+u) ω)) :=
    ae_all_iff.2 fun k => ae_matrixBrownian_simpleOn_posShift_of_grid hB hInd x₀ (hs k)
      T t m ht hStart hEnd hMesh
  filter_upwards [hShift] with ω hω
  intro u hu
  have hS : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 0) := by
    simpa only [s, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu₀ : (0 : ℝ) < u := hu.1
  obtain ⟨k, hk⟩ := (hS.eventually_lt_const hu₀).exists
  have hku : s k ≤ u := NNReal.coe_le_coe.1 hk.le
  have hv : u-s k ≤ T := tsub_le_self.trans hu.2
  simpa only [add_tsub_cancel_of_le hku] using hω k (u-s k) hv

end LevyProbe
