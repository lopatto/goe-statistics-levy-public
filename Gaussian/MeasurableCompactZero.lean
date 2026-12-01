module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-! A unique zero in a compact search domain is measurable in the input parameter. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- A measurable scalar residual, continuous in the trial value, selects its
unique zero measurably on every sample where it has one. The construction uses
one countable dense sequence and is defined on the entire sample space. -/
theorem exists_measurable_compactZero {Ω K : Type*} [MeasurableSpace Ω]
    [MetricSpace K] [CompactSpace K] [Nonempty K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    {R : Ω × K → ℝ} (hR : Measurable R) (hC : ∀ ω, Continuous (fun x => R (ω,x))) :
    ∃ F : Ω → K, Measurable F ∧ ∀ ω x, R (ω,x) = 0 →
      (∀ z : K, R (ω,z) = 0 → z = x) → F ω = x := by
  classical
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq K
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let Q (k m : ℕ) (ω : Ω) : Prop := |R (ω,r m)| < ε k
  have hAbs : Measurable (fun x : ℝ => |x|) := continuous_id.abs.measurable
  have hQ (k m : ℕ) : MeasurableSet {ω | Q k m ω} :=
    measurableSet_lt (hAbs.comp (hR.comp (measurable_id.prodMk measurable_const))) measurable_const
  let A (k m : ℕ) (ω : Ω) : Prop := Q k m ω ∨ (m = 0 ∧ ∀ j, ¬Q k j ω)
  have hA (k m : ℕ) : MeasurableSet {ω | A k m ω} := by
    have hAll : MeasurableSet {ω | ∀ j, ¬Q k j ω} := by
      rw [show {ω | ∀ j, ¬Q k j ω} = ⋂ j, {ω | Q k j ω}ᶜ by ext ω; simp]
      exact MeasurableSet.iInter fun j => (hQ k j).compl
    by_cases hm : m = 0
    · simpa only [A,hm,true_and,Set.ofPred_or] using (hQ k m).union hAll
    · simpa only [A,hm,false_and,or_false] using hQ k m
  have hHas (k : ℕ) (ω : Ω) : ∃ m, A k m ω := by
    by_cases h : ∃ m, Q k m ω
    · obtain ⟨m,hm⟩ := h
      exact ⟨m,Or.inl hm⟩
    · exact ⟨0,Or.inr ⟨rfl,fun m hm => h ⟨m,hm⟩⟩⟩
  let f (k : ℕ) (ω : Ω) := r (Nat.find (hHas k ω))
  have hF (k : ℕ) : Measurable (f k) :=
    Measurable.find (p:=A k) (fun _ => measurable_const) (hA k) (hHas k)
  let F (ω : Ω) := limUnder atTop (fun k => f k ω)
  have hM : Measurable F :=
    (StronglyMeasurable.limUnder (fun k => (hF k).stronglyMeasurable)).measurable
  refine ⟨F,hM,?_⟩
  intro ω x hx hUnique
  have hSmall (k : ℕ) : |R (ω,f k ω)| < ε k := by
    let U := {z | |R (ω,z)| < ε k}
    have hU : IsOpen U := isOpen_lt (hC ω).abs continuous_const
    have hxU : x ∈ U := by change |R (ω,x)| < ε k; rw [hx,abs_zero]; exact hε k
    obtain ⟨m,hm⟩ := hr.exists_mem_open hU ⟨x,hxU⟩
    rcases Nat.find_spec (hHas k ω) with h | h
    · exact h
    · exact (h.2 m hm).elim
  have ht : Tendsto (fun k => f k ω) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    let S := {z : K | η ≤ dist z x}
    have hS : IsClosed S := isClosed_le continuous_const (continuous_id.dist continuous_const)
    by_cases hs : S.Nonempty
    · obtain ⟨z,hz,hMin⟩ := hS.isCompact.exists_isMinOn hs (hC ω).abs.continuousOn
      have hVal : 0 < |R (ω,z)| := by
        apply abs_pos.2
        intro h
        have he := hUnique z h
        change η ≤ dist z x at hz
        rw [he,dist_self] at hz
        exact hη.not_ge hz
      have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hε₀.eventually (Iio_mem_nhds hVal)] with k hk
      apply lt_of_not_ge
      intro hnot
      exact ((hMin hnot).trans_lt ((hSmall k).trans hk)).false
    · exact Eventually.of_forall fun k => lt_of_not_ge fun h => hs ⟨f k ω,h⟩
  exact ht.limUnder_eq

end LevyProbe
