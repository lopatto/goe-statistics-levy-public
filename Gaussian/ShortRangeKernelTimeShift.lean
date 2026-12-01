module

public import Gaussian.ShortRangeAnchoredColumn
public import Gaussian.ShortRangeShiftedPrefix
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The selected kernel is unchanged by a common spatial center or a deterministic time shift. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal Matrix

namespace LevyProbe

/-- A shortened rate is invariant under a common spatial translation of the particles. -/
theorem shortRangeIndexRate_sub_common {n : ℕ} (left right radius : ℕ) (scale : ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    shortRangeIndexRate left right radius scale (fun i => x i-c) =
      shortRangeIndexRate left right radius scale x := by
  funext i j
  unfold shortRangeIndexRate
  have h : (x i-c)-(x j-c) = x i-x j := by ring
  rw [h]

/-- The finite generator equation is covariant under a common deterministic shift of
its two dates. The generator and probability normalization are kept as given. -/
theorem ShortRangeKernelOn.later {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b q c : ℝ} {K : ℝ → ℝ → Matrix ι ι ℝ}
    (hK : ShortRangeKernelOn rate a b K) (ha : a ≤ q) (hb : c+q ≤ b) :
    ShortRangeKernelOn (fun t => rate (t+q)) 0 c (fun u v => K (u+q) (v+q)) := by
  let shift (v : ℝ) := v+q
  have hS (u : ℝ) (hu : u ∈ Icc (0:ℝ) c) : shift u ∈ Icc a b :=
    ⟨ha.trans (by dsimp [shift]; linarith only [hu.1]),(add_le_add_left hu.2 q).trans hb⟩
  constructor
  · exact fun u hu => hK.initial _ (hS u hu)
  · intro u hu j t ht
    have hMaps : MapsTo shift (Icc u c) (Icc (shift u) b) := by
      intro v hv
      exact ⟨add_le_add_left hv.1 q,(add_le_add_left hv.2 q).trans hb⟩
    have hShift : HasDerivWithinAt shift 1 (Icc u c) t := ((hasDerivAt_id t).add_const q).hasDerivWithinAt
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hEntry := hasDerivWithinAt_pi.mp (hK.solution _ (hS u hu) j (shift t) (hMaps ht)) i
    simpa only [mul_one,Function.comp_def,shift] using hEntry.comp t hShift hMaps

/-- On an actual later, recentered path, the anchored column is exactly the original
measurable kernel from the deterministic restart date to the observation date. -/
theorem shortRangeAnchoredColumn_later_eq {n : ℕ} {q U T : ℝ≥0}
    (hqU : q+U ≤ T) (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (X : DysonWindowPath n T) (hX : X ∈ shortRangeDistinctParticlePaths n 0 T)
    (center : C(Icc (0:ℝ) (T:ℝ),ℝ)) (i j : Fin n)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) :
    let Y := dysonWindowLater hqU (X-dysonWindowCommonRate n center)
    shortRangeAnchoredColumn (fun _ : Unit => Y) left right radius scale j t () i =
      shortRangeMeasurableParticleKernel left right radius scale i j (X,((q:ℝ),t+(q:ℝ))) := by
  intro Y
  let hT := NNReal.coe_nonneg T
  let hU := NNReal.coe_nonneg U
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hU Y
  let A := shortRangeParticleRatePath left right radius scale X
  let C := shortRangeParticleRatePath left right radius scale Y
  let K := shortRangeRatePathKernel A
  let L := shortRangeRatePathKernel C
  let R (r : ℝ) := shortRangeIndexRate left right radius scale (x (r+(q:ℝ)))
  let S (r : ℝ) := shortRangeIndexRate left right radius scale (y r)
  have hEnd : (U:ℝ)+(q:ℝ) ≤ (T:ℝ) := by
    rw [add_comm]
    exact_mod_cast hqU
  have hMem (r : ℝ) (hr : r ∈ Icc (0:ℝ) U) : r+(q:ℝ) ∈ Icc (0:ℝ) (T:ℝ) :=
    ⟨add_nonneg hr.1 q.coe_nonneg,(add_le_add_left hr.2 _).trans hEnd⟩
  have hY : Y ∈ shortRangeDistinctParticlePaths n 0 U := by
    intro r a b he
    let v : Icc (0:ℝ) (T:ℝ) := ⟨r.val+(q:ℝ),hMem r.val r.property⟩
    apply hX v
    have he' : X v a-center v = X v b-center v := he
    linarith only [he']
  have hSpecX := shortRangeParticleKernel_spec left right radius scale hX x
    (fun t => extendDysonWindowPath_of_mem hT _ t.property)
  have hSpecY := shortRangeParticleKernel_spec left right radius scale hY y
    (fun t => extendDysonWindowPath_of_mem hU _ t.property)
  have hK : ShortRangeKernelOn R 0 U (fun s t => K (s+(q:ℝ)) (t+(q:ℝ))) :=
    hSpecX.later q.coe_nonneg hEnd
  have hL : ShortRangeKernelOn S 0 U L := hSpecY
  have hR (a b : Fin n) : ContinuousOn (fun r => R r a b) (Icc 0 (U:ℝ)) := by
    have hContinuous := continuousOn_shortRangeComparisonKernelRate (fun _ : Unit => X)
      (fun u _ => x u) left right radius scale (ω:=()) hX
      (fun t => extendDysonWindowPath_of_mem hT _ t.property) a b
    exact hContinuous.comp (continuous_id.add continuous_const).continuousOn hMem
  have hS (a b : Fin n) : ContinuousOn (fun r => S r a b) (Icc 0 (U:ℝ)) :=
    continuousOn_shortRangeComparisonKernelRate (fun _ : Unit => Y)
      (fun u _ => y u) left right radius scale (ω:=()) hY
      (fun t => extendDysonWindowPath_of_mem hU _ t.property) a b
  have hSym (z : Fin n → ℝ) (a b : Fin n) :=
    shortRangeIndexRate_comm left right radius scale z a b
  have hNonneg (z : Fin n → ℝ) (a b : Fin n) :=
    shortRangeIndexRate_nonneg left right radius hScale z a b
  have hEq : EqOn R S (Icc (0:ℝ) t) := by
    intro r hr
    have hr' := Icc_subset_Icc_right ht.2 hr
    let v : Icc (0:ℝ) (T:ℝ) := ⟨r+(q:ℝ),hMem r hr'⟩
    unfold R S y x
    rw [extendDysonWindowPath_of_mem hU Y hr',extendDysonWindowPath_of_mem hT X (hMem r hr')]
    exact (shortRangeIndexRate_sub_common left right radius scale (X v) (center v)).symm
  have hEntries := hK.entry_eq_of_rates_eqOn hL le_rfl hR hS
    (fun r _ => hSym (x (r+(q:ℝ)))) (fun r _ => hSym (y r))
    (fun r _ => hNonneg (x (r+(q:ℝ)))) (fun r _ => hNonneg (y r))
    (left_mem_Icc.2 hU) ht hEq i j
  have htX : ((q:ℝ),t+(q:ℝ)) ∈ shortRangeTimeTriangle 0 T :=
    ⟨q.coe_nonneg,by linarith only [ht.1],(hMem t ht).2⟩
  calc
    _ = L 0 t i j := by
      unfold shortRangeAnchoredColumn shortRangeComparisonKernelWeight
      rw [projIcc_of_mem hU ht,one_mul]
      exact shortRangeMeasurableParticleKernel_apply left right radius hScale Y ⟨le_rfl,ht.1,ht.2⟩ i j
    _ = K q (t+(q:ℝ)) i j := by simpa only [zero_add] using hEntries.symm
    _ = _ := (shortRangeMeasurableParticleKernel_apply left right radius hScale X htX i j).symm

end LevyProbe
