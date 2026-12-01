module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.HasLaw
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Finite-vector laws pass through coordinatewise mean-square convergence. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace LevyProbe

/-- For a finite real vector, coordinatewise convergence in measure implies joint convergence
in measure in the product topology. -/
theorem tendstoInMeasure_finite_real_pi {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {l : Filter κ} {X : κ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (hT : ∀ i, TendstoInMeasure P (fun k ω => X k ω i) l (fun ω => Y ω i)) :
    TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let E (i : ι) (k : κ) : Set Ω := {ω | ε ≤ dist (X k ω i) (Y ω i)}
  have hEach (i : ι) : Tendsto (fun k => P (E i k)) l (𝓝 0) :=
    (tendstoInMeasure_iff_dist.1 (hT i)) ε hε
  have hSum : Tendsto (fun k => ∑ i, P (E i k)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hEach i)
  have hSubset (k : κ) : {ω | ε ≤ dist (X k ω) (Y ω)} ⊆ ⋃ i, E i k := by
    intro ω hω
    by_contra ht
    have hEachLt (i : ι) : dist (X k ω i) (Y ω i) < ε :=
      lt_of_not_ge (fun h => ht (mem_iUnion.2 ⟨i, h⟩))
    exact (not_lt_of_ge hω) ((dist_pi_lt_iff hε).2 hEachLt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => zero_le) ?_
  intro k
  exact (measure_mono (hSubset k)).trans (measure_iUnion_fintype_le P _)

/-- A finite vector of approximations that shares a joint law at all sufficiently late indices
retains that law in the limit if its coordinates converge as real `L²` functions. -/
theorem hasLaw_finite_real_pi_of_coordinate_L2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure (ι → ℝ)}
    {F : ℕ → Ω → ι → ℝ} {Y : ι → Lp ℝ 2 P}
    (hMem : ∀ k i, MemLp (fun ω => F k ω i) 2 P)
    (hT : ∀ i, Tendsto (fun k => (hMem k i).toLp (fun ω => F k ω i)) atTop (𝓝 (Y i)))
    (hLaw : ∀ᶠ k in atTop, HasLaw (F k) ν P) :
    HasLaw (fun ω i => Y i ω) ν P := by
  let X (k : ℕ) (ω : Ω) (i : ι) := (hMem k i).toLp (fun w => F k w i) ω
  have hAE (k : ℕ) : X k =ᵐ[P] F k := by
    filter_upwards [ae_all_iff.2 (fun i => (hMem k i).coeFn_toLp)] with ω hω
    exact funext hω
  have hXLaw : ∀ᶠ k in atTop, HasLaw (X k) ν P := hLaw.mono fun k hk => hk.congr (hAE k)
  have hConv : TendstoInMeasure P X atTop (fun ω i => Y i ω) :=
    tendstoInMeasure_finite_real_pi (fun i => tendstoInMeasure_of_tendsto_Lp (hT i))
  obtain ⟨φ, hφ, hLimit⟩ := hConv.exists_seq_tendsto_ae
  exact HasLaw.of_ae_tendsto_metrizable (hφ.tendsto_atTop.eventually hXLaw) hLimit

end LevyProbe
