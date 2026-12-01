module

public import Gaussian.MatrixBrownianRankGridLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform mean-square continuity of real Dyson rank tests at positive times. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: the expected squared distance between two rank tests
is uniformly small for nearby deterministic times in a compact positive-time interval. -/
theorem exists_matrixBrownianRankTest_meanSquare_modulus {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    (i : Fin n) {a T : ℝ≥0} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let Q (t : ℝ≥0) (ω : Ω) := ascendingGOERankTest i
      (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω))
    ∃ δ > (0 : ℝ), ∀ u ∈ Icc a T, ∀ v ∈ Icc a T, dist u v < δ →
      (∫ ω, ‖Q u ω - Q v ω‖^2 ∂P) ≤ ε := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro H₀ Q
  have hQ (t : ℝ≥0) : AEMeasurable (Q t) P :=
    (measurable_ascendingGOERankTest i).comp_aemeasurable
      (hasLaw_realUpperEntries_matrixBrownian (fun ij => (hB ij).toIsPreBrownianReal) hInd x₀ t).aemeasurable
  have hNorm (t : ℝ≥0) (ω : Ω) : ‖Q t ω‖ = 1 := norm_ascendingGOERankTest _ _
  by_contra! h
  have hCounter (k : ℕ) : ∃ u ∈ Icc a T, ∃ v ∈ Icc a T,
      dist u v < 1 / ((k : ℝ)+1) ∧ ε < ∫ ω, ‖Q u ω-Q v ω‖^2 ∂P :=
    h _ (by positivity)
  choose u hu v hv hNear hLarge using hCounter
  let V (k : ℕ) (ω : Ω) := ‖Q (u k) ω - Q (v k) ω‖ ^ 2
  have hSmall : Tendsto (fun k : ℕ => 1 / ((k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hPoint : ∀ᵐ ω ∂P, Tendsto (fun k => V k ω) atTop (𝓝 0) := by
    filter_upwards [ae_continuousOn_matrixBrownianRankTest hB hInd x₀ i (T := T) ha] with ω hω
    let f (t : ℝ≥0) := Q t ω
    have hUC : UniformContinuousOn f (Icc a T) := isCompact_Icc.uniformContinuousOn_of_continuous hω
    have hz : Tendsto (fun k => dist (f (u k)) (f (v k))) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.2
      intro ρ hρ
      obtain ⟨δ, hδ, hLocal⟩ := Metric.uniformContinuousOn_iff.1 hUC ρ hρ
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hSmall.eventually_lt_const hδ)
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hLocal (u k) (hu k) (v k) (hv k) ((hNear k).trans (hK k hk))
    simpa only [V, f, dist_eq_norm, zero_pow (by decide : (2:ℕ) ≠ 0)] using hz.pow 2
  have hb (k : ℕ) (ω : Ω) : ‖V k ω‖ ≤ 4 := by
    have hle : ‖Q (u k) ω - Q (v k) ω‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hNorm, hNorm]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Q (u k) ω - Q (v k) ω‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by norm_num)
  have hIntegral : Tendsto (fun k => ∫ ω, V k ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := P) (F := V) (f := fun _ : Ω => (0 : ℝ))
        (fun _ => (4 : ℝ))
        (fun k => (((hQ (u k)).sub (hQ (v k))).norm.pow_const 2).aestronglyMeasurable)
        (integrable_const _) (fun k => ae_of_all _ (hb k)) hPoint
  obtain ⟨k, hk⟩ := (hIntegral.eventually_lt_const hε).exists
  exact (not_lt_of_ge hk.le) (hLarge k)


/-- A modulus attached to any deterministic mesh-width sequence tending to zero.
It bounds the expected squared gap uniformly over all finer observations. -/
theorem exists_tendsto_matrixBrownianRankTest_errorBound {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    (i : Fin n) {a T : ℝ≥0} (ha : 0 < a) {mesh : ℕ → ℝ}
    (hMesh : Tendsto mesh atTop (𝓝 0)) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let Q (t : ℝ≥0) (ω : Ω) := ascendingGOERankTest i
      (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω))
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ k, ∀ u ∈ Icc a T, ∀ v ∈ Icc a T, dist u v ≤ mesh k →
        (∫ ω, ‖Q u ω-Q v ω‖^2 ∂P) ≤ e k := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro H₀ Q
  let cost (u v : ℝ≥0) := ∫ ω, ‖Q u ω - Q v ω‖^2 ∂P
  let E (k : ℕ) : Set ℝ := {z | z = 0 ∨ ∃ u ∈ Icc a T, ∃ v ∈ Icc a T,
    dist u v ≤ mesh k ∧ z = cost u v}
  have h0 (k : ℕ) : 0 ∈ E k := Or.inl rfl
  have hCost (u v : ℝ≥0) : cost u v ≤ 4 := by
    have hQ (t : ℝ≥0) (ω : Ω) : ‖Q t ω‖ = 1 := norm_ascendingGOERankTest _ _
    have hp (ω : Ω) : ‖Q u ω - Q v ω‖^2 ≤ 4 := by
      have h : ‖Q u ω - Q v ω‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hQ, hQ]; norm_num)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
    simpa [cost] using
      integral_mono_of_nonneg (ae_of_all P fun ω => sq_nonneg ‖Q u ω - Q v ω‖)
        (integrable_const (4 : ℝ)) (ae_of_all P hp)
  have hb (k : ℕ) : BddAbove (E k) := by
    refine ⟨4, ?_⟩
    intro z hz
    rcases hz with hz | ⟨u, _, v, _, _, rfl⟩
    · subst z
      norm_num
    · exact hCost u v
  let e (k : ℕ) := sSup (E k)
  refine ⟨e, ?_, fun k u hu v hv hnear => le_csSup (hb k) (Or.inr ⟨u, hu, v, hv, hnear, rfl⟩)⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ, hδ, hBound⟩ :=
    exists_matrixBrownianRankTest_meanSquare_modulus hB hInd x₀ i (T := T) ha (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hMesh.eventually_lt_const hδ)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup (hb k) (h0 k))]
  refine (csSup_le ⟨0, h0 k⟩ ?_).trans_lt (half_lt_self hε)
  intro z hz
  rcases hz with hz | ⟨u, hu, v, hv, hnear, rfl⟩
  · subst z
    exact (half_pos hε).le
  · exact hBound u hu v hv (hnear.trans_lt (hK k hk))

end LevyProbe
