module

public import Gaussian.ShortRangeKernelPathMap
public import Gaussian.ShortRangeRigidityRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A measurable kernel for the LSY cutoff along actual particle paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped Matrix

namespace LevyProbe

variable {n : ℕ} {a b : ℝ}

/-- The continuous particle-path space on the comparison window. -/
abbrev ShortRangeParticlePath (n : ℕ) (a b : ℝ) := C(Icc a b, Fin n → ℝ)

/-- The particle paths without a collision on the comparison window. -/
def shortRangeDistinctParticlePaths (n : ℕ) (a b : ℝ) : Set (ShortRangeParticlePath n a b) :=
  {x | ∀ t, Function.Injective (x t)}

/-- A compact continuous collision-free path has a uniform positive gap. -/
theorem exists_pos_shortRangeUniformGap (x : ShortRangeParticlePath n a b)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b) :
    ∃ g > 0, ∀ (t : Icc a b) (i j : Fin n), i ≠ j → g ≤ |x t i-x t j| := by
  let gap (ij : Fin n × Fin n) (t : Icc a b) := if ij.1 = ij.2 then 1 else |x t ij.1-x t ij.2|
  let S : Set ℝ := (⋃ ij, Set.range (gap ij)) ∪ {1}
  have hCont (ij : Fin n × Fin n) : Continuous (gap ij) := by
    by_cases h : ij.1 = ij.2
    · simpa only [gap, ite_eq_left h] using (continuous_const : Continuous (fun _ : Icc a b => (1:ℝ)))
    · simpa only [gap, ite_eq_right h, Pi.sub_apply, Function.comp_apply] using
        (((continuous_apply ij.1).comp x.continuous).sub ((continuous_apply ij.2).comp x.continuous)).abs
  have hS : IsCompact S := (isCompact_iUnion fun ij => isCompact_range (hCont ij)).union isCompact_singleton
  obtain ⟨g,hg,hMin⟩ := hS.exists_isMinOn ⟨1, Or.inr rfl⟩ continuousOn_id
  have hPos (u : ℝ) (hu : u ∈ S) : 0 < u := by
    rcases hu with hu | hu
    · obtain ⟨ij, t, rfl⟩ := mem_iUnion.mp hu
      by_cases hij : ij.1 = ij.2
      · simp [gap, hij]
      · simpa only [gap, ite_eq_right hij] using abs_pos.mpr (sub_ne_zero.mpr ((hx t).ne hij))
    · simpa only [mem_singleton_iff.mp hu] using (zero_lt_one : (0:ℝ) < 1)
  refine ⟨g, hPos g hg, fun t i j hij => ?_⟩
  have hMem : gap (i,j) t ∈ S := Or.inl (mem_iUnion.mpr ⟨(i,j),mem_range_self t⟩)
  have h : g ≤ gap (i,j) t := hMin hMem
  simpa only [gap, Prod.fst, Prod.snd, ite_eq_right hij] using h

theorem isOpen_shortRangeDistinctParticlePaths (n : ℕ) (a b : ℝ) :
    IsOpen (shortRangeDistinctParticlePaths n a b) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨g,hg,hGap⟩ := exists_pos_shortRangeUniformGap x hx
  refine ⟨g/3, by positivity, ?_⟩
  intro y hy t i j hEq
  by_contra hij
  have hNorm : ‖y-x‖ < g/3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hNear (k : Fin n) : |y t k - x t k| < g/3 :=
    ((norm_le_pi_norm ((y-x) t) k).trans ((y-x).norm_coe_le_norm t)).trans_lt hNorm
  have hPair := abs_sub_le (x t i) (y t i) (x t j)
  rw [abs_sub_comm (x t i) (y t i), hEq] at hPair
  have hNearI := hNear i
  rw [hEq] at hNearI
  linarith only [hGap t i j hij, hPair, hNearI, hNear j, hg]

theorem continuous_shortRangeIndexRate_on_distinct (x : ShortRangeParticlePath n a b)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b) (left right radius : ℕ) (scale : ℝ) :
    Continuous (fun t => shortRangeIndexRate left right radius scale (x t)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : shortRangeIndexAdjacent left right radius i j
  · have hi := (continuous_apply i).comp x.continuous
    have hj := (continuous_apply j).comp x.continuous
    simp only [shortRangeIndexRate, ite_eq_left hij]
    refine ((continuous_const : Continuous (fun _ : Icc a b => scale)).mul (((hi.sub hj).pow 2).inv₀ fun t =>
      pow_ne_zero _ (sub_ne_zero.mpr ((hx t).ne hij.1)))).congr fun _ => ?_
    rfl
  · simpa only [shortRangeIndexRate, ite_eq_right hij] using (continuous_const : Continuous (fun _ : Icc a b => (0:ℝ)))

/-- On the collision-free paths the rate path is the exact LSY rate.
The zero rate path extends it measurably across paths with collisions. -/
def shortRangeParticleRatePath (left right radius : ℕ) (scale : ℝ)
    (x : ShortRangeParticlePath n a b) : ShortRangeRatePath (Fin n) a b := by
  classical
  exact if hx : x ∈ shortRangeDistinctParticlePaths n a b then
    ⟨fun t => shortRangeIndexRate left right radius scale (x t),
      continuous_shortRangeIndexRate_on_distinct x hx left right radius scale⟩ else 0

theorem shortRangeParticleRatePath_apply (left right radius : ℕ) (scale : ℝ)
    {x : ShortRangeParticlePath n a b} (hx : x ∈ shortRangeDistinctParticlePaths n a b) (t : Icc a b) :
    shortRangeParticleRatePath left right radius scale x t = shortRangeIndexRate left right radius scale (x t) := by
  classical
  simp only [shortRangeParticleRatePath, dite_eq_left hx, ContinuousMap.coe_mk]

theorem measurable_shortRangeParticleRatePath (left right radius : ℕ) (scale : ℝ) :
    Measurable (shortRangeParticleRatePath (n := n) (a := a) (b := b) left right radius scale) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hi : Measurable (fun x : ShortRangeParticlePath n a b => x t i) :=
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  have hj : Measurable (fun x : ShortRangeParticlePath n a b => x t j) :=
    (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t)
  have hCoord : Measurable (fun x : ShortRangeParticlePath n a b => shortRangeIndexRate left right radius scale (x t) i j) := by
    by_cases h : shortRangeIndexAdjacent left right radius i j
    · simpa only [shortRangeIndexRate, ite_eq_left h, Pi.sub_apply, Pi.inv_apply] using
        (((hi.sub hj).pow_const 2).inv.const_mul scale)
    · simpa only [shortRangeIndexRate, ite_eq_right h] using
        (measurable_const : Measurable (fun _ : ShortRangeParticlePath n a b => (0:ℝ)))
  have hMeasure : Measurable (fun x : ShortRangeParticlePath n a b =>
      if x ∈ shortRangeDistinctParticlePaths n a b then shortRangeIndexRate left right radius scale (x t) i j else 0) :=
    Measurable.ite (isOpen_shortRangeDistinctParticlePaths n a b).measurableSet hCoord measurable_const
  convert hMeasure using 1
  funext x
  by_cases hx : x ∈ shortRangeDistinctParticlePaths n a b
  · rw [shortRangeParticleRatePath_apply _ _ _ _ hx, ite_eq_left hx]
  · simp only [shortRangeParticleRatePath, dite_eq_right hx, ContinuousMap.zero_apply, Pi.zero_apply, ite_eq_right hx]

theorem shortRangeParticleRatePath_mem_admissible (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (x : ShortRangeParticlePath n a b) :
    shortRangeParticleRatePath left right radius scale x ∈ shortRangeRatePathAdmissible (Fin n) a b := by
  classical
  intro t i j
  by_cases hx : x ∈ shortRangeDistinctParticlePaths n a b
  · rw [shortRangeParticleRatePath_apply _ _ _ _ hx]
    exact ⟨shortRangeIndexRate_comm left right radius scale (x t) i j,
      shortRangeIndexRate_nonneg left right radius hScale (x t) i j⟩
  · simp only [shortRangeParticleRatePath, dite_eq_right hx, ContinuousMap.zero_apply, Pi.zero_apply, le_refl, and_self]

/-- A jointly measurable version of the actual cutoff transition entry. -/
def shortRangeMeasurableParticleKernel (left right radius : ℕ) (scale : ℝ) (i j : Fin n)
    (p : ShortRangeParticlePath n a b × (ℝ × ℝ)) : ℝ :=
  shortRangeMeasurableKernelEntry i j (shortRangeParticleRatePath left right radius scale p.1, p.2)

theorem measurable_shortRangeMeasurableParticleKernel (left right radius : ℕ) (scale : ℝ) (i j : Fin n) :
    Measurable (shortRangeMeasurableParticleKernel (a := a) (b := b) left right radius scale i j) :=
  (measurable_shortRangeMeasurableKernelEntry i j).comp
    (((measurable_shortRangeParticleRatePath left right radius scale).comp measurable_fst).prodMk measurable_snd)

/-- On the time triangle the measurable version is exactly the finite
kernel, so it can be used in probabilistic section and averaging estimates. -/
theorem shortRangeMeasurableParticleKernel_apply (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (x : ShortRangeParticlePath n a b) {s t : ℝ} (ht : (s,t) ∈ shortRangeTimeTriangle a b) (i j : Fin n) :
    shortRangeMeasurableParticleKernel left right radius scale i j (x,(s,t)) =
      shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale x) s t i j :=
  shortRangeMeasurableKernelEntry_apply i j (shortRangeParticleRatePath_mem_admissible left right radius hScale x) ht

/-- `universalityperturbation2`: the selected kernel solves the actual
reciprocal-square rate equation along each collision-free path. -/
theorem shortRangeParticleKernel_spec (left right radius : ℕ) (scale : ℝ)
    {x : ShortRangeParticlePath n a b} (hx : x ∈ shortRangeDistinctParticlePaths n a b)
    (z : ℝ → Fin n → ℝ) (hZ : ∀ t : Icc a b, z t.val = x t) :
    ShortRangeKernelOn (fun t => shortRangeIndexRate left right radius scale (z t)) a b
      (shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale x)) := by
  let A := shortRangeParticleRatePath left right radius scale x
  have h := shortRangeRatePathKernel_spec A
  refine ⟨h.initial, fun s hs j t ht => ?_⟩
  have ht' : t ∈ Icc a b := Icc_subset_Icc_left hs.1 ht
  have hEq : shortRangeRatePathExtend A t = shortRangeIndexRate left right radius scale (z t) := by
    rw [shortRangeRatePathExtend_apply A ht', show A = shortRangeParticleRatePath left right radius scale x from rfl,
      shortRangeParticleRatePath_apply _ _ _ _ hx, hZ ⟨t,ht'⟩]
  exact hEq ▸ (h.solution s hs j t ht)

end LevyProbe
