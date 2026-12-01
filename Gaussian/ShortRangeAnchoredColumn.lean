module

public import Gaussian.ShortRangeComparisonKernelAmplitude
public import Gaussian.ShortRangeKernelPrefix
public import Gaussian.DysonRankMeasurableDriver

/-! The actual anchored kernel column on a deterministic compact window. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace LevyProbe

variable {Ω : Type*} {n : ℕ} {T : ℝ≥0}

/-- Outside the window use the nearest endpoint of the same selected kernel column. -/
def shortRangeAnchoredColumn (X : Ω → DysonWindowPath n T) (left right radius : ℕ)
    (scale : ℝ) (source : Fin n) (s : ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  shortRangeComparisonKernelWeight X left right radius scale 1 source
    (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s).val ω i

/-- The anchored column integrates its instantaneous reciprocal-square generator throughout
the window. Its extension is continuous, including outside the window. -/
theorem shortRangeAnchoredColumn_equation (X : Ω → DysonWindowPath n T) (left right radius : ℕ)
    {scale : ℝ} (hScale : 0 ≤ scale) (source : Fin n) (ω : Ω)
    (hX : X ω ∈ shortRangeDistinctParticlePaths n 0 T) :
    let x := extendDysonWindowPath (NNReal.coe_nonneg T) (X ω)
    let f (s : ℝ) (i : Fin n) := shortRangeAnchoredColumn X left right radius scale source s ω i
    let d (s : ℝ) := shortRangeGenerator (shortRangeIndexRate left right radius scale (x s)) (f s)
    (∀ i, Continuous (fun s => d s i)) ∧
      (∀ i, f 0 i = if i = source then 1 else 0) ∧
      ∀ s ∈ Icc (0:ℝ) T, ∀ i, f s i = f 0 i + ∫ u in (0:ℝ)..s, d u i := by
  classical
  intro x f d
  let hT := NNReal.coe_nonneg T
  let y (s : ℝ) (_ : Ω) := x s
  let w (s : ℝ) := shortRangeComparisonKernelWeight X left right radius scale 1 source s ω
  have hY (s : Icc (0:ℝ) T) : y s.val ω = X ω s := extendDysonWindowPath_of_mem hT _ s.property
  have hW := shortRangeComparisonKernelWeight_solution X y left right radius hScale 1 source hT hX hY
  have hRate := continuousOn_shortRangeComparisonKernelRate X y left right radius scale hX hY
  have hW' := hW.continuousOn
  have hF : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hW').comp continuous_projIcc
  have hD (i j : Fin n) : Continuous (fun s => shortRangeIndexRate left right radius scale (x s) i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_shortRangeIndexRate_on_distinct (X ω) hX left right radius scale))).comp continuous_projIcc
  have hEq (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : f s = w s := by
    unfold f shortRangeAnchoredColumn w
    rw [projIcc_of_mem _ hs]
  have h0 := hEq 0 (left_mem_Icc.2 hT)
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold d shortRangeGenerator
    exact continuous_finsetSum _ fun j _ => (hD i j).mul
      (((continuous_apply j).comp hF).sub ((continuous_apply i).comp hF))
  · intro i
    rw [show f 0 i = w 0 i from congrFun h0 i]
    unfold w shortRangeComparisonKernelWeight
    rw [one_mul,shortRangeMeasurableParticleKernel_apply left right radius hScale _ ⟨le_rfl,le_rfl,hT⟩]
    have hK := (shortRangeRatePathKernel_spec (shortRangeParticleRatePath left right radius scale (X ω))).initial
      0 (left_mem_Icc.2 hT)
    rw [hK]
    simp [Matrix.one_apply]
  · intro s hs i
    have hInt := hW.integral_generator_eq hRate le_rfl hs.1 hs.2 i
    have hIntEq : (∫ u in (0:ℝ)..s, d u i) =
        ∫ u in (0:ℝ)..s, shortRangeGenerator (shortRangeIndexRate left right radius scale (y u ω)) (w u) i := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      change shortRangeGenerator (shortRangeIndexRate left right radius scale (x t)) (f t) i = _
      rw [hEq t (Icc_subset_Icc_right hs.2 ht)]
    rw [hIntEq,hInt,show f s i = w s i from congrFun (hEq s hs) i,show f 0 i = w 0 i from congrFun h0 i]
    ring

/-- The anchored column and its instantaneous generator are adapted at every date.
The kernel restriction identity uses only the observed collision-free prefix. -/
theorem shortRangeAnchoredColumn_adapted {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (X : Ω → DysonWindowPath n T) (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (source : Fin n) (hDistinct : ∀ ω, X ω ∈ shortRangeDistinctParticlePaths n 0 T)
    (hPrefix : ∀ (u : ℝ≥0) (hu : u ≤ T), Measurable[ℱ u] (fun ω =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (X ω))) (s : ℝ≥0) :
    let f (ω : Ω) (i : Fin n) := shortRangeAnchoredColumn X left right radius scale source s ω i
    let d (ω : Ω) := shortRangeGenerator (shortRangeIndexRate left right radius scale
      (extendDysonWindowPath (NNReal.coe_nonneg T) (X ω) s)) (f ω)
    (∀ i, Measurable[ℱ s] (fun ω => f ω i)) ∧ ∀ i, Measurable[ℱ s] (fun ω => d ω i) := by
  intro f d
  let u := min s T
  have hu : u ≤ T := min_le_right _ _
  have hus : u ≤ s := min_le_left _ _
  have hClock : (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) (s:ℝ)).val = u := by
    rw [coe_projIcc, max_eq_right (le_min (NNReal.coe_nonneg T) (NNReal.coe_nonneg s)),min_comm]
    rfl
  let Y (ω : Ω) := restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (X ω)
  have hY ω : Y ω ∈ shortRangeDistinctParticlePaths n 0 u :=
    fun t => hDistinct ω ⟨t.val,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu) t.property⟩
  have hf (i : Fin n) : Measurable[ℱ s] (fun ω => f ω i) := by
    have hEq (ω : Ω) : f ω i = shortRangeMeasurableParticleKernel left right radius scale i source (Y ω,(0,u)) := by
      unfold f shortRangeAnchoredColumn shortRangeComparisonKernelWeight
      rw [hClock,one_mul]
      exact shortRangeMeasurableParticleKernel_eq_of_prefix (NNReal.coe_le_coe.mpr hu) left right radius hScale
        (X ω) (Y ω) (hDistinct ω) (hY ω) ⟨le_rfl,NNReal.coe_nonneg u⟩ ⟨NNReal.coe_nonneg u,le_rfl⟩
        (fun _ _ => rfl) i source
    simp_rw [hEq]
    exact ((measurable_shortRangeMeasurableParticleKernel left right radius scale i source).comp
      ((hPrefix u hu).prodMk measurable_const)).mono (ℱ.mono hus) le_rfl
  refine ⟨hf,?_⟩
  intro i
  have hX := measurable_extendDysonWindowPath_of_adapted_prefix X hPrefix s
  have hx (j : Fin n) := (measurable_pi_apply j).comp hX
  unfold d shortRangeGenerator
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ((hf j).sub (hf i))
  by_cases hij : shortRangeIndexAdjacent left right radius i j
  · simpa only [shortRangeIndexRate,ite_eq_left hij,Function.comp_apply,Pi.sub_apply,Pi.inv_apply] using
      (((hx i).sub (hx j)).pow_const 2).inv.const_mul scale
  · simp only [shortRangeIndexRate,ite_eq_right hij]
    exact measurable_const

end LevyProbe
