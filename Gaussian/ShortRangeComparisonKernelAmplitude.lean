module

public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.ShortRangeParticleKernelMap
public import Gaussian.ShortRangePointSourceSmoothing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! The actual scaled masked-kernel column satisfies the integrated amplitude equation. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

theorem ShortRangeSolutionOn.continuousOn_generator {rate : ℝ → ι → ι → ℝ}
    {w : ℝ → ι → ℝ} {S : Set ℝ} (hw : ShortRangeSolutionOn rate w S)
    (hRate : ∀ i j, ContinuousOn (fun t => rate t i j) S) (i : ι) :
    ContinuousOn (fun t => shortRangeGenerator (rate t) (w t) i) S := by
  unfold shortRangeGenerator
  have hW (i : ι) : ContinuousOn (fun t => w t i) S := (continuous_apply i).comp_continuousOn hw.continuousOn
  exact continuousOn_finsetSum _ fun j _ => (hRate i j).mul ((hW j).sub (hW i))

/-- The continuous coordinate generator integrates to the actual
amplitude increment on every subinterval of a finite solution. -/
theorem ShortRangeSolutionOn.integral_generator_eq {rate : ℝ → ι → ι → ℝ}
    {w : ℝ → ι → ℝ} {a b s t : ℝ} (hw : ShortRangeSolutionOn rate w (Icc a b))
    (hRate : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (i : ι) :
    (∫ u in s..t, shortRangeGenerator (rate u) (w u) i) = w t i-w s i := by
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hC : ContinuousOn (fun u => w u i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hw.continuousOn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hC.mono hSub)
    (fun u hu => ((hasDerivWithinAt_pi.mp (hw u (hSub (Ioo_subset_Icc_self hu))) i).mono hSub).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)) (((hw.continuousOn_generator hRate i).mono hSub).intervalIntegrable_of_Icc hst)

variable {Ω : Type*} {n : ℕ} {start last : ℝ}

/-- The normalized column of the same selected measurable masked kernel
used in the distributional comparison. -/
def shortRangeComparisonKernelWeight (path : Ω → ShortRangeParticlePath n start last)
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source : Fin n) (t : ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  amplitude*shortRangeMeasurableParticleKernel left right radius rateScale i source (path ω,(start,t))

/-- The full path and time parameters are jointly measurable for the
scaled cutoff-kernel amplitude. -/
theorem measurable_shortRangeComparisonKernelWeight [MeasurableSpace Ω]
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source i : Fin n) :
    Measurable (fun q : ℝ × Ω => shortRangeComparisonKernelWeight path left right radius rateScale amplitude
      source q.1 q.2 i) := by
  unfold shortRangeComparisonKernelWeight
  exact ((measurable_shortRangeMeasurableParticleKernel left right radius rateScale i source).comp
    ((hPath.comp measurable_snd).prodMk (measurable_const.prodMk measurable_fst))).const_mul amplitude

/-- The actual comparison coefficients use the reciprocal-square masked
rate at the moving particles and the rescaled point-source amplitude. -/
def shortRangeComparisonKernelPaths (path : Ω → ShortRangeParticlePath n start last)
    (position particleDrift : ℝ → Ω → Fin n → ℝ) (profile : ShortRangeComparisonProfile Ω)
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source : Fin n) : ShortRangeComparisonPaths Ω (Fin n) where
  weight := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source
  position := position
  amplitudeDrift := fun t ω => shortRangeGenerator (shortRangeIndexRate left right radius rateScale (position t ω))
    (shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω)
  particleDrift := particleDrift
  profile := profile

/-- The scaled column selected by the jointly measurable kernel satisfies
the original finite linear equation on every collision-free realization. -/
theorem shortRangeComparisonKernelWeight_solution
    (path : Ω → ShortRangeParticlePath n start last) (position : ℝ → Ω → Fin n → ℝ)
    (left right radius : ℕ) {rateScale : ℝ} (hScale : 0 ≤ rateScale) (amplitude : ℝ) (source : Fin n)
    {ω : Ω} (hStart : start ≤ last) (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t) :
    ShortRangeSolutionOn (fun t => shortRangeIndexRate left right radius rateScale (position t ω))
      (fun t => shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω)
      (Icc start last) := by
  let A := shortRangeParticleRatePath left right radius rateScale (path ω)
  let U := shortRangeRatePathKernel A
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source
  have hU := shortRangeParticleKernel_spec left right radius rateScale hDistinct (fun t => position t ω) hPosition
  have hCol := hU.solution_scaled_column ⟨le_rfl,hStart⟩ source amplitude
  have hEq (t : ℝ) (ht : t ∈ Icc start last) : w t ω = fun i => amplitude*U start t i source := by
    funext i
    unfold w shortRangeComparisonKernelWeight
    rw [shortRangeMeasurableParticleKernel_apply left right radius hScale (path ω) ⟨le_rfl,ht.1,ht.2⟩]
  intro t ht
  have hDeriv := (hCol t ht).congr (fun u hu => hEq u hu) (hEq t ht)
  change HasDerivWithinAt (fun u => w u ω)
    (shortRangeGenerator (shortRangeIndexRate left right radius rateScale (position t ω))
      (fun i => amplitude*U start t i source)) (Icc start last) t at hDeriv
  rw [← hEq t ht] at hDeriv
  exact hDeriv

/-- The actual instantaneous rate, viewed on the collision-free compact
path, is continuous in time. -/
theorem continuousOn_shortRangeComparisonKernelRate
    (path : Ω → ShortRangeParticlePath n start last) (position : ℝ → Ω → Fin n → ℝ)
    (left right radius : ℕ) (scale : ℝ) {ω : Ω}
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t) (i j : Fin n) :
    ContinuousOn (fun t => shortRangeIndexRate left right radius scale (position t ω) i j) (Icc start last) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hPath := continuous_shortRangeIndexRate_on_distinct (path ω) hDistinct left right radius scale
  have h := (continuous_apply j).comp ((continuous_apply i).comp hPath)
  exact h.congr (fun t => by
    change shortRangeIndexRate left right radius scale (path ω t) i j =
      shortRangeIndexRate left right radius scale (position t.val ω) i j
    rw [hPosition t])

/-- On the actual compact cutoff path the point-source amplitude is
integrated exactly, and the particle equation supplies the remaining
part of the comparison dynamics. -/
theorem shortRangeComparisonKernelPaths_integratedOn
    (path : Ω → ShortRangeParticlePath n start last) (position r : ℝ → Ω → Fin n → ℝ)
    (profile : ShortRangeComparisonProfile Ω) (left right radius : ℕ) {rateScale : ℝ}
    (hScale : 0 ≤ rateScale) (amplitude : ℝ) (source : Fin n) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (σ : ℝ) {a b : ℝ≥0} {ω : Ω} (ha : start ≤ a) (hab : a ≤ b) (hb : (b:ℝ) ≤ last)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t)
    (hParticle : ∀ s t : ℝ≥0, a ≤ s → s ≤ t → t ≤ b → ∀ i,
      position t ω i-position s ω i = σ*(B i t ω-B i s ω)+(∫ u in (s:ℝ)..t, r u ω i)) :
    (shortRangeComparisonKernelPaths path position r profile left right radius rateScale amplitude source).IntegratedOn
      B σ a b ω := by
  have hStartLast : start ≤ last := ha.trans ((show (a:ℝ) ≤ b by exact_mod_cast hab).trans hb)
  have hW := shortRangeComparisonKernelWeight_solution path position left right radius hScale amplitude source
    hStartLast hDistinct hPosition
  have hR := continuousOn_shortRangeComparisonKernelRate path position left right radius rateScale hDistinct hPosition
  constructor
  · intro s t has hst htb i
    exact (hW.integral_generator_eq hR (ha.trans (by exact_mod_cast has)) (by exact_mod_cast hst)
      ((show (t:ℝ) ≤ b by exact_mod_cast htb).trans hb) i).symm
  · exact hParticle

end LevyProbe
