module

public import Gaussian.PositiveTimePathLabelLipschitz
import Mathlib.Topology.ExtendFrom

/-! Continuous real-axis limits of locally Lipschitz upper-half-plane transforms. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace LevyProbe

/-- A Lipschitz map into a complete metric space has a single limit at each
point of the closure of its domain. -/
theorem exists_tendsto_nhdsWithin_of_lipschitzOnWith
    {X E : Type*} [PseudoMetricSpace X] [MetricSpace E] [CompleteSpace E]
    {S : Set X} {f : X → E} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    {x : X} (hx : x ∈ closure S) : ∃ z, Tendsto f (𝓝[S] x) (𝓝 z) := by
  let _ : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h : Cauchy (map f (𝓝[S] x)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance,?_⟩
    intro ε hε
    let r := ε/(2*((L:ℝ)+1))
    have hr : 0 < r := by dsimp [r]; positivity
    let V := S ∩ Metric.ball x r
    have hV : V ∈ 𝓝[S] x := inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hr)
    refine ⟨f '' V,image_mem_map hV,?_⟩
    rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩ _ ⟨q,⟨hq,hq'⟩,rfl⟩
    have hd : dist p q ≤ 2*r := by
      have h := dist_triangle_right p q x
      have hp'' := Metric.mem_ball.1 hp'
      have hq'' := Metric.mem_ball.1 hq'
      linarith only [h,hp'',hq'']
    calc
      dist (f p) (f q) ≤ (L:ℝ)*dist p q := hf.dist_le_mul p hp q hq
      _ ≤ (L:ℝ)*(2*r) := mul_le_mul_of_nonneg_left hd L.coe_nonneg
      _ < ((L:ℝ)+1)*(2*r) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := by dsimp [r]; field_simp
  exact cauchy_iff_exists_le_nhds.1 h

/-- A moving positive-height subordination argument approaching the boundary
inherits the boundary limit of its locally Lipschitz initial transform. -/
theorem exists_tendsto_rate_of_boundary_argument
    {X E A : Type*} [PseudoMetricSpace X] [MetricSpace E] [CompleteSpace E]
    {S : Set X} {f : X → E} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    {x : X} (hx : x ∈ closure S) {F : Filter A} {w : A → X} {rate : A → E}
    (hw : Tendsto w F (𝓝 x)) (hwS : ∀ᶠ a in F, w a ∈ S)
    (hrate : ∀ᶠ a in F, f (w a) = rate a) :
    ∃ z, Tendsto f (𝓝[S] x) (𝓝 z) ∧ Tendsto rate F (𝓝 z) := by
  obtain ⟨z,hz⟩ := exists_tendsto_nhdsWithin_of_lipschitzOnWith hf hx
  exact ⟨z,hz,(hz.comp (tendsto_nhdsWithin_iff.2 ⟨hw,hwS⟩)).congr' hrate⟩

end LevyProbe
