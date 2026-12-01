module

public import Gaussian.ShortRangeComparisonKernelAmplitude

/-! Measurability and continuity of the evaluated comparison drift. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

variable {Ω : Type*} {n : ℕ} {start last : ℝ}

theorem measurable_shortRangeComparisonKernelAmplitudeDrift [MeasurableSpace Ω]
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (position particleDrift : ℝ → Ω → Fin n → ℝ) (profile : ShortRangeComparisonProfile Ω)
    (hPos : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source i : Fin n) :
    Measurable (fun q : ℝ × Ω => (shortRangeComparisonKernelPaths path position particleDrift profile
      left right radius rateScale amplitude source).amplitudeDrift q.1 q.2 i) := by
  change Measurable (fun q : ℝ × Ω => shortRangeGenerator
    (shortRangeIndexRate left right radius rateScale (position q.1 q.2))
    (shortRangeComparisonKernelWeight path left right radius rateScale amplitude source q.1 q.2) i)
  unfold shortRangeGenerator
  have hW (j : Fin n) := measurable_shortRangeComparisonKernelWeight path hPath left right radius rateScale amplitude source j
  refine Finset.measurable_sum _ fun j _ => ?_
  apply Measurable.mul _ ((hW j).sub (hW i))
  by_cases h : shortRangeIndexAdjacent left right radius i j
  · simpa only [shortRangeIndexRate,ite_eq_left h,Pi.sub_apply,Pi.inv_apply] using
      (((hPos i).sub (hPos j)).pow_const 2).inv.const_mul rateScale
  · simpa only [shortRangeIndexRate,ite_eq_right h] using (measurable_const : Measurable (fun _ : ℝ × Ω => (0:ℝ)))

/-- Evaluating a jointly measurable profile at the particle path preserves joint measurability. -/
theorem measurable_shortRangeComparisonProfile_eval [MeasurableSpace Ω] (f : ℝ → Ω → ℝ → ℝ)
    (hf : Measurable (fun q : ℝ × Ω × ℝ => f q.1 q.2.1 q.2.2))
    (z : ℝ → Ω → ℝ) (hz : Measurable (fun q : ℝ × Ω => z q.1 q.2)) :
    Measurable (fun q : ℝ × Ω => f q.1 q.2 (z q.1 q.2)) :=
  hf.comp (measurable_fst.prodMk (measurable_snd.prodMk hz))

/-- A continuous time-space profile evaluated at a continuous moving position is continuous. -/
theorem continuousOn_shortRangeComparisonProfile_eval (f : ℝ → ℝ → ℝ) {S : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (S ×ˢ univ)) (z : ℝ → ℝ) (hz : ContinuousOn z S) :
    ContinuousOn (fun t => f t (z t)) S :=
  hf.comp (continuousOn_id.prodMk hz) (fun _ ht => ⟨ht,mem_univ _⟩)

namespace ShortRangeComparisonPaths

variable {ι : Type*} [Fintype ι] (p : ShortRangeComparisonPaths Ω ι)

/-- The exact normalized Itô energy drift is jointly measurable. -/
theorem measurable_drift [MeasurableSpace Ω] {scale σ : ℝ}
    (hv : ∀ i, Measurable (fun q : ℝ × Ω => p.diff q.1 q.2 i))
    (hft : ∀ i, Measurable (fun q : ℝ × Ω => p.timeDeriv q.1 q.2 i))
    (hg : ∀ i, Measurable (fun q : ℝ × Ω => p.grad q.1 q.2 i))
    (hh : ∀ i, Measurable (fun q : ℝ × Ω => p.hess q.1 q.2 i))
    (hd : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hr : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i)) :
    Measurable (fun q : ℝ × Ω => p.drift scale σ q.1 q.2) := by
  unfold drift shortRangeComparisonEnergyCellDrift
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul scale
  exact (((hv i).const_mul 2).mul ((hd i).sub
    (((hft i).add ((hg i).mul (hr i))).add (((hh i).mul_const (σ^2)).div_const 2)))).add
    (((hg i).pow_const 2).mul_const (σ^2))

/-- On continuous comparison paths the exact normalized energy drift is continuous. -/
theorem continuousOn_drift {S : Set ℝ} (scale σ : ℝ) (ω : Ω)
    (hv : ∀ i, ContinuousOn (fun t => p.diff t ω i) S)
    (hft : ∀ i, ContinuousOn (fun t => p.timeDeriv t ω i) S)
    (hg : ∀ i, ContinuousOn (fun t => p.grad t ω i) S)
    (hh : ∀ i, ContinuousOn (fun t => p.hess t ω i) S)
    (hd : ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) S)
    (hr : ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) S) :
    ContinuousOn (fun t => p.drift scale σ t ω) S := by
  unfold drift shortRangeComparisonEnergyCellDrift
  refine (continuousOn_finsetSum _ fun i _ => ?_).const_mul scale
  exact (((hv i).const_mul 2).mul ((hd i).sub
    (((hft i).add ((hg i).mul (hr i))).add (((hh i).mul_const (σ^2)).div_const 2)))).add
    (((hg i).pow 2).mul_const (σ^2))

end ShortRangeComparisonPaths
end LevyProbe
