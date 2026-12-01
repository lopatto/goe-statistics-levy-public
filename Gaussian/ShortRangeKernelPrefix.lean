module

public import Gaussian.ShortRangeKernelObservables

/-! The selected cutoff kernel uses only its start-to-observation path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- Restricting the terminal endpoint preserves the finite linear equation. -/
theorem ShortRangeKernelOn.restrict_end {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a c b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U) (hcb : c ≤ b) : ShortRangeKernelOn rate a c U := by
  constructor
  · exact fun s hs => hU.initial s (Icc_subset_Icc_right hcb hs)
  · intro s hs j t ht
    exact (hU.solution s (Icc_subset_Icc_right hcb hs) j t (Icc_subset_Icc_right hcb ht)).mono
      (Icc_subset_Icc_right hcb)

/-- `universalityperturbation2`: the two kernel entries agree when their
rates agree on the actual start-to-observation interval. -/
theorem ShortRangeKernelOn.entry_eq_of_rates_eqOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → ι → ι → ℝ} {a c b : ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn A a b U) (hV : ShortRangeKernelOn B a c V) (hcb : c ≤ b)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc a b))
    (hB : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a c))
    (hSymA : ∀ t ∈ Icc a b, ∀ i j, A t i j = A t j i)
    (hSymB : ∀ t ∈ Icc a c, ∀ i j, B t i j = B t j i)
    (hRateA : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ A t i j)
    (hRateB : ∀ t ∈ Icc a c, ∀ i j, 0 ≤ B t i j)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc s c) (hEq : EqOn A B (Icc s t)) (i j : ι) :
    U s t i j = V s t i j := by
  have h := (hU.restrict_end hcb).abs_entry_sub_le_of_rate_diff hV
    (fun k l => (hA k l).mono (Icc_subset_Icc_right hcb)) hB
    (fun t ht => hSymA t (Icc_subset_Icc_right hcb ht)) hSymB
    (fun t ht => hRateA t (Icc_subset_Icc_right hcb ht)) hRateB le_rfl hs ht
    (fun u hu k l => by rw [hEq hu, sub_self, abs_zero]) i j
  have h0 : |U s t i j - V s t i j| ≤ 0 := by simpa only [mul_zero] using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))

/-- If two collision-free paths agree on the evolution interval, their
selected measurable kernel entries agree even if their horizons differ. -/
theorem shortRangeMeasurableParticleKernel_eq_of_prefix {n : ℕ} {a c b : ℝ} (hcb : c ≤ b)
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (x : ShortRangeParticlePath n a b) (y : ShortRangeParticlePath n a c)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b) (hy : y ∈ shortRangeDistinctParticlePaths n a c)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc s c)
    (hSame : ∀ u (hu : u ∈ Icc s t),
      x ⟨u,Icc_subset_Icc hs.1 (ht.2.trans hcb) hu⟩ = y ⟨u,Icc_subset_Icc hs.1 ht.2 hu⟩)
    (i j : Fin n) :
    shortRangeMeasurableParticleKernel left right radius scale i j (x,(s,t)) =
      shortRangeMeasurableParticleKernel left right radius scale i j (y,(s,t)) := by
  let A := shortRangeParticleRatePath left right radius scale x
  let B := shortRangeParticleRatePath left right radius scale y
  have hA : A ∈ shortRangeRatePathAdmissible (Fin n) a b :=
    shortRangeParticleRatePath_mem_admissible left right radius hScale x
  have hB : B ∈ shortRangeRatePathAdmissible (Fin n) a c :=
    shortRangeParticleRatePath_mem_admissible left right radius hScale y
  have hSym {d : ℝ} (D : ShortRangeRatePath (Fin n) a d) (hD : D ∈ shortRangeRatePathAdmissible (Fin n) a d)
      (u : ℝ) (hu : u ∈ Icc a d) (k l : Fin n) : shortRangeRatePathExtend D u k l = shortRangeRatePathExtend D u l k := by
    simp only [shortRangeRatePathExtend_apply D hu]
    exact (hD ⟨u,hu⟩ k l).1
  have hRate {d : ℝ} (D : ShortRangeRatePath (Fin n) a d) (hD : D ∈ shortRangeRatePathAdmissible (Fin n) a d)
      (u : ℝ) (hu : u ∈ Icc a d) (k l : Fin n) : 0 ≤ shortRangeRatePathExtend D u k l := by
    simp only [shortRangeRatePathExtend_apply D hu]
    exact (hD ⟨u,hu⟩ k l).2
  rw [shortRangeMeasurableParticleKernel_apply left right radius hScale x ⟨hs.1,ht.1,ht.2.trans hcb⟩,
    shortRangeMeasurableParticleKernel_apply left right radius hScale y ⟨hs.1,ht.1,ht.2⟩]
  refine (shortRangeRatePathKernel_spec A).entry_eq_of_rates_eqOn (shortRangeRatePathKernel_spec B) hcb
    (continuousOn_shortRangeRatePathExtend A) (continuousOn_shortRangeRatePathExtend B)
    (hSym A hA) (hSym B hB) (hRate A hA) (hRate B hB) hs ht ?_ i j
  intro u hu
  rw [shortRangeRatePathExtend_apply A (Icc_subset_Icc hs.1 (ht.2.trans hcb) hu),
    shortRangeRatePathExtend_apply B (Icc_subset_Icc hs.1 ht.2 hu)]
  change shortRangeParticleRatePath left right radius scale x _ = shortRangeParticleRatePath left right radius scale y _
  rw [shortRangeParticleRatePath_apply left right radius scale hx,
    shortRangeParticleRatePath_apply left right radius scale hy, hSame u hu]

end LevyProbe
