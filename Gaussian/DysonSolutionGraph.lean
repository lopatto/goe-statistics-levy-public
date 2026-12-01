module

public import Gaussian.DysonSolutionPathSpace
public import TauCeti.MeasureTheory.Constructions.Polish.Graph
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The deterministic collision-free Dyson solution has a measurable functional graph. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Rigidity Set Topology
open scoped BigOperators

namespace LevyProbe

/-- The graph records the initial data, the additive signal, and its collision-free solution
on a compact real time interval. -/
def dysonWindowSolutionGraph (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Set (((Fin n → ℝ) × DysonWindowPath n T) × DysonWindowPath n T) :=
  {p | extendDysonWindowPath hT p.2 0 = p.1.1 ∧
    DysonPathOn T (extendDysonWindowPath hT p.1.2) (extendDysonWindowPath hT p.2)}

/-- The solution graph is Borel. The ordered chamber condition is open in the compact-open
topology, and all drift equalities can be tested using dyadic sums at countably many times. -/
theorem measurableSet_dysonWindowSolutionGraph (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet (dysonWindowSolutionGraph n hT) := by
  let J := Icc (0:ℝ) T
  let z₀ : J := ⟨0, le_rfl, hT⟩
  let E := ((Fin n → ℝ) × DysonWindowPath n T) × DysonWindowPath n T
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense J
  let _ : Countable D := hDc
  let I : Set E := {p | p.2 z₀ = p.1.1}
  let O : Set E := {p | ∀ v : J, StrictMono (p.2 v)}
  let L (p : E) (v : J) (i : Fin n) := p.2 v i - p.1.1 i - p.1.2 v i
  let C : Set E := ⋂ v : D, ⋂ i : Fin n,
    {p | Tendsto (fun k => dysonWindowDriftSum v.val i k p.2) atTop (𝓝 (L p v.val i))}
  have hI : MeasurableSet I := measurableSet_eq_fun
    ((ContinuousMap.measurable_eval z₀).comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hO : MeasurableSet O := by
    have hOpen := ContinuousMap.isOpen_setOfPred_mapsTo (X:=J) isCompact_univ (isOpen_chamber n)
    have hMeas := hOpen.measurableSet.preimage (measurable_snd : Measurable (Prod.snd : E → DysonWindowPath n T))
    simpa only [O, Set.preimage_ofPred_eq, Set.mapsTo_univ_iff, Set.range_subset_iff,
      Rigidity.chamber, Set.mem_ofPred_eq] using hMeas
  have hL (v : J) (i : Fin n) : Measurable (fun p : E => L p v i) := by
    have he : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
    have hv : Measurable (fun x : DysonWindowPath n T => x v i) :=
      he.comp (ContinuousMap.measurable_eval v)
    exact ((hv.comp measurable_snd).sub (he.comp (measurable_fst.comp measurable_fst))).sub
      (hv.comp (measurable_snd.comp measurable_fst))
  have hC : MeasurableSet C := MeasurableSet.iInter fun v => MeasurableSet.iInter fun i =>
    measurableSet_tendsto_fun (fun k => (measurable_dysonWindowDriftSum v.val i k).comp measurable_snd)
      (hL v.val i)
  have hG : dysonWindowSolutionGraph n hT = I ∩ (O ∩ C) := by
    ext p
    change (extendDysonWindowPath hT p.2 0 = p.1.1 ∧
      DysonPathOn T (extendDysonWindowPath hT p.1.2) (extendDysonWindowPath hT p.2)) ↔ _
    have hZ : extendDysonWindowPath hT p.2 0 = p.2 z₀ := extendDysonWindowPath_of_mem _ _ z₀.property
    constructor
    · rintro ⟨h₀,hPath⟩
      have hSimple (v : J) : StrictMono (p.2 v) := by
        have h := hPath.strictMono v.val v.property
        rw [extendDysonWindowPath_of_mem _ _ v.property] at h
        exact h
      refine ⟨hZ.symm.trans h₀, hSimple, ?_⟩
      simp only [C, Set.mem_iInter, Set.mem_ofPred_eq]
      intro v i
      have he := hPath.integral_eq v.val.val v.val.property i
      rw [extendDysonWindowPath_of_mem hT p.2 v.val.property,
        extendDysonWindowPath_of_mem hT p.1.2 v.val.property, h₀] at he
      have hr : L p v.val i = ∫ u in (0:ℝ)..v.val.val, dysonRepulsion (extendDysonWindowPath hT p.2 u) i := by
        unfold L
        linarith
      rw [hr]
      exact tendsto_dysonWindowDriftSum hT _ hSimple _ _
    · rintro ⟨hp₀, hSimple, hCond⟩
      change p.2 z₀ = p.1.1 at hp₀
      have hp₀' := hZ.trans hp₀
      rw [show C = ⋂ v : D, ⋂ i : Fin n,
        {p | Tendsto (fun k => dysonWindowDriftSum v.val i k p.2) atTop (𝓝 (L p v.val i))} from rfl] at hCond
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hCond
      have hS (t : ℝ) : StrictMono (extendDysonWindowPath hT p.2 t) := hSimple (projIcc 0 T hT t)
      refine ⟨hp₀', ⟨(continuous_extendDysonWindowPath hT p.2).continuousOn, fun t _ => hS t, ?_⟩⟩
      intro t ht i
      let d (u : ℝ) := dysonRepulsion (extendDysonWindowPath hT p.2 u) i
      have hd : Continuous d := continuous_dysonRepulsion_coordinate
        (continuous_extendDysonWindowPath hT p.2) hS i
      let f (v : J) := p.2 v i
      let g (v : J) := p.1.1 i + p.1.2 v i + ∫ u in (0:ℝ)..v.val, d u
      have hf : Continuous f := (continuous_apply i).comp p.2.continuous
      have hg : Continuous g := by
        unfold g
        exact (continuous_const.add ((continuous_apply i).comp p.1.2.continuous)).add
          ((intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 0).comp continuous_subtype_val)
      have he : f = g := Continuous.ext_on hDd hf hg fun v hv => by
        have he := tendsto_nhds_unique (hCond ⟨v,hv⟩ i) (tendsto_dysonWindowDriftSum hT _ hSimple v i)
        change p.2 v i - p.1.1 i - p.1.2 v i = ∫ u in (0:ℝ)..v.val, d u at he
        change p.2 v i = p.1.1 i + p.1.2 v i + ∫ u in (0:ℝ)..v.val, d u
        linarith
      rw [extendDysonWindowPath_of_mem hT p.2 ht, extendDysonWindowPath_of_mem hT p.1.2 ht, hp₀']
      exact congr_fun he (⟨t,ht⟩ : J)
  rw [hG]
  exact hI.inter (hO.inter hC)

/-- For the same initial data and driving signal the graph has at most one solution. -/
theorem injOn_fst_dysonWindowSolutionGraph (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    InjOn Prod.fst (dysonWindowSolutionGraph n hT) := by
  rintro ⟨p,x⟩ hx ⟨q,y⟩ hy hEq
  change p = q at hEq
  subst q
  change extendDysonWindowPath hT x 0 = p.1 ∧ DysonPathOn T (extendDysonWindowPath hT p.2)
    (extendDysonWindowPath hT x) at hx
  change extendDysonWindowPath hT y 0 = p.1 ∧ DysonPathOn T (extendDysonWindowPath hT p.2)
    (extendDysonWindowPath hT y) at hy
  have h := hx.2.eqOn_of_initial_eq hy.2 (hx.1.trans hy.1.symm)
  refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
  have he := h t.property
  rw [extendDysonWindowPath_of_mem hT x t.property, extendDysonWindowPath_of_mem hT y t.property] at he
  exact he

/-- The pairs of initial data and signal admitting a collision-free solution form a Borel set. -/
theorem measurableSet_dysonWindowSolvable (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet (Prod.fst '' dysonWindowSolutionGraph n hT) := by
  have h := (measurableSet_dysonWindowSolutionGraph n hT).measurableEmbedding_domRestrict_fst
    (injOn_fst_dysonWindowSolutionGraph n hT)
  rw [← Set.range_domRestrict Prod.fst (dysonWindowSolutionGraph n hT)]
  exact h.measurableSet_range

/-- The compact-time Dyson solution is a measurable function of its initial data and signal,
on every pair where a collision-free solution exists. -/
theorem exists_measurable_dysonWindowSolutionMap (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T,
      Measurable S ∧ ∀ p ∈ Prod.fst '' dysonWindowSolutionGraph n hT, (p, S p) ∈ dysonWindowSolutionGraph n hT := by
  let G := dysonWindowSolutionGraph n hT
  have hEmb := (measurableSet_dysonWindowSolutionGraph n hT).measurableEmbedding_domRestrict_fst
    (injOn_fst_dysonWindowSolutionGraph n hT)
  let solution (p : G) := p.val.2
  have hSolution : Measurable solution := measurable_snd.comp measurable_subtype_coe
  obtain ⟨S,hS,hEq⟩ := hEmb.exists_measurable_extend hSolution (fun _ => ⟨0⟩)
  refine ⟨S,hS,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hS' := congr_fun hEq (⟨p,hp⟩ : G)
  change S p.1 = p.2 at hS'
  rw [hS']
  exact hp

end LevyProbe
