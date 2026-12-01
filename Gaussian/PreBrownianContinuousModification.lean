module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Probability.HasLaw

/-! Continuous versions of pre-Brownian paths by transferring the law on dense time sets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- A pre-Brownian process on a space carrying Brownian motion has a continuous modification.
Its law on each countable dense set of times is concentrated on restrictions of continuous
paths. Enlarging the dense set by any fixed time identifies the modification there. -/
theorem exists_isBrownianReal_modification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X B : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hB : IsBrownianReal B P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧ (∀ t, X t =ᵐ[P] Y t) := by
  classical
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hGood (D : Set ℝ≥0) (hc : D.Countable) (hd : Dense D) :
      ∀ᵐ ω ∂P, ∃ c : C(ℝ≥0, ℝ), ∀ t ∈ D, c t = X t ω := by
    let _ : Countable D := hc
    let f (ω : Ω) (t : D) := X t ω
    let g (ω : Ω) (t : D) := B t ω
    have hf : AEMeasurable f P := aemeasurable_pi_iff.2 fun t => hX.aemeasurable t
    have hg : AEMeasurable g P := aemeasurable_pi_iff.2 fun t => hB.aemeasurable t
    have hLaw : HasLaw f (P.map g) P := by
      refine (hasLaw_pi_iff_forall_finset_restrict hf).2 fun I => ?_
      let J := I.map (⟨Subtype.val, Subtype.val_injective⟩ : D ↪ ℝ≥0)
      let pull (z : J → ℝ) (i : I) := z ⟨i.val.val, Finset.mem_map.2 ⟨i.val, i.property, rfl⟩⟩
      have hp : Measurable pull := Measurable.of_eval fun i => measurable_pi_apply _
      have hXJ := (hasLaw_map hp.aemeasurable).comp (hX.hasLaw J)
      have hBJ := (hasLaw_map hp.aemeasurable).comp (hB.hasLaw J)
      have hG := (hasLaw_map (Finset.measurable_restrict I).aemeasurable).comp (hasLaw_map hg)
      exact ⟨hXJ.aemeasurable, hXJ.map_eq.trans (hBJ.map_eq.symm.trans hG.map_eq)⟩
    let e (c : C(ℝ≥0, ℝ)) (t : D) := c t
    have he : Continuous e := continuous_pi fun t => continuous_eval_const t.val
    have hi : Function.Injective e := by
      intro c d h
      apply ContinuousMap.ext
      exact congr_fun (Continuous.ext_on hd c.continuous d.continuous
        fun t ht => congr_fun h (⟨t, ht⟩ : D))
    have hm : MeasurableSet (Set.range e) := (he.measurableEmbedding hi).measurableSet_range
    have hBd : ∀ᵐ ω ∂P, g ω ∈ Set.range e := hB.cont.mono fun ω hω =>
      ⟨⟨fun t => B t ω, hω⟩, rfl⟩
    have hMap : ∀ᵐ z ∂P.map g, z ∈ Set.range e := (ae_map_iff hg hm).2 hBd
    filter_upwards [hLaw.ae hMap] with ω hω
    obtain ⟨c, hc⟩ := hω
    exact ⟨c, fun t ht => congr_fun hc (⟨t, ht⟩ : D)⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let good (ω : Ω) := ∃ c : C(ℝ≥0, ℝ), ∀ t ∈ D, c t = X t ω
  let path (ω : Ω) : C(ℝ≥0, ℝ) := if h : good ω then h.choose else 0
  let Y (t : ℝ≥0) (ω : Ω) := path ω t
  have hEq (t : ℝ≥0) : X t =ᵐ[P] Y t := by
    have hEnlarge := hGood (insert t D) (hDc.insert t) (hDd.mono (Set.subset_insert _ _))
    filter_upwards [hGood D hDc hDd, hEnlarge] with ω hω htω
    obtain ⟨c, hc⟩ := htω
    have hPath : path ω = c := by
      apply ContinuousMap.ext
      exact congr_fun (Continuous.ext_on hDd (path ω).continuous c.continuous fun u hu => by
        rw [show path ω = hω.choose from dite_eq_left hω, hω.choose_spec u hu, hc u (Set.mem_insert_of_mem _ hu)])
    exact (hc t (Set.mem_insert _ _)).symm.trans (congrArg (fun z : C(ℝ≥0, ℝ) => z t) hPath).symm
  exact ⟨Y, ⟨hX.congr hEq, ae_of_all _ fun ω => (path ω).continuous⟩, hEq⟩

end LevyProbe
