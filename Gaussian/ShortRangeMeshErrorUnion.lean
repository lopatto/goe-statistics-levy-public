module

public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A finite collection of mesh errors vanishing in probability. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace LevyProbe

/-- Finite nonnegative error envelopes preserve convergence in probability
on any common good event. The bad events need only be compared as sets. -/
theorem tendsto_measure_good_abs_gt_of_finite_errors {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (good : Set Ω) (f : ℕ → Ω → ℝ) (errors : κ → ℕ → Ω → ℝ)
    {threshold cut : ℝ} (hCut : (Fintype.card κ:ℝ)*cut ≤ threshold)
    (hSum : ∀ᶠ m in atTop, ∀ ω ∈ good, |f m ω| ≤ ∑ i, errors i m ω)
    (hProb : ∀ i, Tendsto (fun m => P (good ∩ {ω | cut < errors i m ω})) atTop (𝓝 0)) :
    Tendsto (fun m => P (good ∩ {ω | threshold < |f m ω|})) atTop (𝓝 0) := by
  let bad (i : κ) (m : ℕ) := good ∩ {ω | cut < errors i m ω}
  have hLimit : Tendsto (fun m => ∑ i, P (bad i m)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hProb i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hSum] with m hm
  have hCover : good ∩ {ω | threshold < |f m ω|} ⊆ ⋃ i ∈ Finset.univ, bad i m := by
    rintro ω ⟨hω,hBad⟩
    by_contra hNo
    have hAll (i : κ) : errors i m ω ≤ cut := by
      apply le_of_not_gt
      intro hi
      exact hNo (mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hω,hi⟩)
    have hBound : (∑ i, errors i m ω) ≤ (Fintype.card κ:ℝ)*cut := by
      calc
        _ ≤ ∑ _i : κ, cut := Finset.sum_le_sum fun i _ => hAll i
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (not_le_of_gt hBad) ((hm ω hω).trans (hBound.trans hCut))
  exact (measure_mono hCover).trans (measure_biUnion_finset_le _ _)

end LevyProbe
