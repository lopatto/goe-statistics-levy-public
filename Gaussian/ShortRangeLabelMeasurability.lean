module

public import Gaussian.DysonSolutionPathSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Countable approximations give jointly measurable versions of a continued label
family and its compact-path derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval

namespace LevyProbe

/-- A continuous version of the shortened paths can be recovered from one fixed countable
set of labels. This gives joint measurability in the sample and the label, including when
the pathwise construction initially gives only an existential continuation. -/
theorem exists_measurable_shortRangeLabelContinuation {n : ℕ} {T : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → I → DysonWindowPath n T} (hZ : ∀ a : I, Measurable (fun ω => Z ω a))
    {S : Ω → Set I} (hS : ∀ a : I, ∀ᵐ ω ∂P, a ∈ S ω) :
    ∃ G : Ω × I → DysonWindowPath n T, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ Y : I → DysonWindowPath n T, Continuous Y → EqOn Y (Z ω) (S ω) →
        ∀ a : I, G (ω,a) = Y a := by
  classical
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq I
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have hNear (k : ℕ) (a : I) : ∃ m, a ∈ Metric.ball (r m) (ε k) := by
    obtain ⟨b,⟨m,rfl⟩,hb⟩ := Metric.mem_closure_iff.1 (hr a) (ε k) (hε k)
    exact ⟨m,by simpa only [Metric.mem_ball,dist_comm] using hb⟩
  let picked (k : ℕ) (a : I) := r (Nat.find (hNear k a))
  let f (k : ℕ) (p : Ω × I) := Z p.1 (picked k p.2)
  have hf (k : ℕ) : Measurable (f k) := by
    exact Measurable.find (p:=fun m (p : Ω × I) => p.2 ∈ Metric.ball (r m) (ε k))
      (fun m => (hZ (r m)).comp measurable_fst)
      (fun m => Metric.isOpen_ball.measurableSet.preimage measurable_snd) (fun p => hNear k p.2)
  let G (p : Ω × I) := limUnder atTop (fun k => f k p)
  have hG : Measurable G := (StronglyMeasurable.limUnder (fun k => (hf k).stronglyMeasurable)).measurable
  refine ⟨G,hG,?_⟩
  have hR : ∀ᵐ ω ∂P, ∀ m, r m ∈ S ω := ae_all_iff.2 (fun m => hS (r m))
  filter_upwards [hR] with ω hw
  intro Y hY hEq a
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k => picked k a) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    filter_upwards [Metric.tendsto_nhds.1 hεLim η hη] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_pos (hε k)] at hk
    have h := Nat.find_spec (hNear k a)
    rw [Metric.mem_ball,dist_comm] at h
    exact h.trans hk
  have hLim : Tendsto (fun k => f k (ω,a)) atTop (𝓝 (Y a)) :=
    (hY.continuousAt.tendsto.comp ht).congr' (Eventually.of_forall fun k =>
      hEq (hw (Nat.find (hNear k a))))
  exact hLim.limUnder_eq

/-- The derivative in the real label has a jointly Borel version wherever the derivative
exists. The version is the limit of a fixed sequence of forward difference quotients. -/
theorem exists_measurable_shortRangeLabelDerivative {n : ℕ} {T : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {G : Ω × I → DysonWindowPath n T} (hG : Measurable G) :
    ∃ D : Ω × ℝ → DysonWindowPath n T, Measurable D ∧
      ∀ (ω : Ω) (a : ℝ) (d : DysonWindowPath n T),
        HasDerivAt (fun β : ℝ => G (ω,projIcc 0 1 zero_le_one β)) d a → D (ω,a) = d := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hq : Measurable q := continuous_projIcc.measurable
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  let f (k : ℕ) (p : Ω × ℝ) := (ε k)⁻¹ • (G (p.1,q (p.2+ε k))-G (p.1,q p.2))
  have hf (k : ℕ) : Measurable (f k) := by
    have hA : Measurable (fun p : Ω × ℝ => (p.1,q (p.2+ε k))) :=
      measurable_fst.prodMk (hq.comp (measurable_snd.add_const _))
    have hB : Measurable (fun p : Ω × ℝ => (p.1,q p.2)) :=
      measurable_fst.prodMk (hq.comp measurable_snd)
    exact ((hG.comp hA).sub (hG.comp hB)).const_smul (ε k)⁻¹
  let D (p : Ω × ℝ) := limUnder atTop (fun k => f k p)
  have hm : Measurable D := (StronglyMeasurable.limUnder (fun k => (hf k).stronglyMeasurable)).measurable
  refine ⟨D,hm,?_⟩
  intro ω a d hd
  have hεLim : Tendsto ε atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall
      fun k => mem_compl_singleton_iff.2 (hε k).ne'⟩
  exact (hd.tendsto_slope_zero.comp hεLim).limUnder_eq

end LevyProbe
