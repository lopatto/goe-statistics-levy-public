module

public import Gaussian.ShortRangeAnchoredPairUnion
public import Gaussian.ShortRangeKernelWindowEvent

/-! Borel two-time finite speed for the kernel selected from the actual path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Matrix

namespace LevyProbe

/-- Whole-window anchored estimates give one Borel event for the selected kernel,
simultaneous in all short time intervals and all three original label alternatives. -/
theorem exists_shortRange_selectedKernel_finiteSpeed_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    {T width : ℝ} (hT : 0 ≤ T) (hWidth : T/(n:ℝ) ≤ width)
    (left right R : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (X : Ω → ShortRangeParticlePath n 0 T) (hX : Measurable X)
    (good : Set Ω) {δ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ δ)
    (center core bridge middle outer speed : ℕ)
    (hCore : core+speed ≤ bridge) (hBridge : bridge+speed ≤ middle) (hOuter : middle+speed ≤ outer)
    {p : ℝ} (hp : p < (n:ℝ)⁻¹) :
    let d (i : Fin n) := Nat.dist i.val center
    let opposite (i j : Fin n) :=
      (i.val ≤ center ∧ center ≤ j.val) ∨ (j.val ≤ center ∧ center ≤ i.val)
    let anchored (i j : Fin n) :=
      (d j ≤ outer ∧ speed < Nat.dist j.val i.val) ∨
        (outer < d j ∧ (d i ≤ middle ∨ opposite j i))
    let target (i j : Fin n) :=
      (d j ≤ middle ∧ 2*speed < Nat.dist j.val i.val) ∨
        (middle < d j ∧ (d i ≤ core ∨ opposite j i))
    (∀ q ∈ Icc (0:ℝ) T, ∀ i j, anchored i j →
      P (good ∩ {w | ∃ t ∈ Icc q (min (q+2*width) T),
        p < |shortRangeMeasurableParticleKernel left right R scale i j (X w,(q,t))|}) ≤ ε) →
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ δ+(n+1:ℝ≥0∞)*(n:ℝ≥0∞)^2*ε ∧
      ∀ w ∈ G, ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc s T, t-s ≤ width →
        ∀ i j, target i j → shortRangeMeasurableParticleKernel left right R scale i j (X w,(s,t)) ≤ (n:ℝ)*p := by
  classical
  intro d opposite anchored target hSection
  let A (w : Ω) := shortRangeParticleRatePath left right R scale (X w)
  let rate (w : Ω) := shortRangeRatePathExtend (A w)
  let U (w : Ω) := shortRangeRatePathKernel (A w)
  let K (w : Ω) (s t : ℝ) (i j : Fin n) :=
    shortRangeMeasurableParticleKernel left right R scale i j (X w,(s,t))
  have hEq (w : Ω) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc s T) (i j : Fin n) :
      K w s t i j = U w s t i j :=
    shortRangeMeasurableParticleKernel_apply left right R hScale (X w) ⟨hs.1,ht.1,ht.2⟩ i j
  have hA (w : Ω) : A w ∈ shortRangeRatePathAdmissible (Fin n) 0 T :=
    shortRangeParticleRatePath_mem_admissible left right R hScale (X w)
  have hRate (w : Ω) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) (i j : Fin n) :
      rate w s i j = rate w s j i ∧ 0 ≤ rate w s i j := by
    change shortRangeRatePathExtend (A w) s i j = shortRangeRatePathExtend (A w) s j i ∧
      0 ≤ shortRangeRatePathExtend (A w) s i j
    rw [shortRangeRatePathExtend_apply _ hs]
    exact hA w ⟨s,hs⟩ i j
  obtain ⟨grid,hCard,hGrid,hCover⟩ := exists_shortRange_uniform_left_time_grid hT hn
  have hCover' (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ∃ q ∈ grid, q ≤ s ∧ s-q ≤ width := by
    obtain ⟨q,hq,hqs,hqDist⟩ := hCover s hs
    rw [sub_zero] at hqDist
    exact ⟨q,hq,hqs,hqDist.trans hWidth⟩
  have hSection' (q : ℝ) (hq : q ∈ grid) :
      P (good ∩ {w | ∃ t ∈ Icc q (min (q+2*width) T), ∃ i j, anchored i j ∧ p < U w q t i j}) ≤
        (n:ℝ≥0∞)^2*ε := by
    refine measure_shortRange_anchoredPairUnion_le P _ good anchored (fun t w i j => U w q t i j) ?_
    intro i j hij
    refine (measure_mono ?_).trans (hSection q (hGrid hq) i j hij)
    rintro w ⟨hw,t,ht,hpU⟩
    refine ⟨hw,t,ht,?_⟩
    change p < |K w q t i j|
    rw [hEq w (hGrid hq) ⟨ht.1,ht.2.trans (min_le_right _ _)⟩ i j]
    exact hpU.trans_le (le_abs_self _)
  have hTwo := measure_shortRangeKernel_twoTimeTail_le P grid hGrid hCover' rate U good hGood
    (fun w _ => shortRangeRatePathKernel_spec (A w)) (fun w _ t ht i j => (hRate w t ht i j).1)
    (fun w _ t ht i j => (hRate w t ht i j).2) center core bridge middle outer speed hCore hBridge hOuter hp hSection'
  let window : Set (ℝ×ℝ) :=
    {a | a.1 ∈ Icc (0:ℝ) T ∧ a.2 ∈ Icc a.1 T ∧ a.2-a.1 ≤ width}
  let edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => target e.1 e.2)
  let G : Set Ω := {w | ∀ a ∈ window, ∀ e ∈ edges, K w a.1 a.2 e.1 e.2 ≤ (n:ℝ)*p}
  have hWindow : window ⊆ shortRangeTimeTriangle 0 T := fun _ ha => ⟨ha.1.1,ha.2.1.1,ha.2.1.2⟩
  refine ⟨G,measurableSet_shortRangeParticleKernel_uniform_le left right R hScale X hX
    window hWindow edges _ continuousOn_const,?_,?_⟩
  · have hSub : Gᶜ ⊆ {w | ∃ s ∈ Icc (0:ℝ) T, ∃ t ∈ Icc s T, t-s ≤ width ∧
        ∃ i j, target i j ∧ (n:ℝ)*p < U w s t i j} := by
      intro w hw
      change ¬ (∀ a ∈ window, ∀ e ∈ edges, K w a.1 a.2 e.1 e.2 ≤ (n:ℝ)*p) at hw
      push Not at hw
      obtain ⟨⟨s,t⟩,⟨hs,ht,hGap⟩,⟨i,j⟩,he,hLarge⟩ := hw
      exact ⟨s,hs,t,ht,hGap,i,j,(Finset.mem_filter.mp he).2,
        hEq w hs ht i j ▸ hLarge⟩
    refine (measure_mono hSub).trans (hTwo.trans ?_)
    rw [mul_assoc]
    gcongr
    exact_mod_cast hCard
  · exact fun w hw s hs t ht hGap i j hij =>
      hw (s,t) ⟨hs,ht,hGap⟩ (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)

end LevyProbe
