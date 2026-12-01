module

public import Gaussian.DysonCellModulus
public import Gaussian.DysonSolutionPathSpace

/-! The deterministic cell estimate applies to the actual integral Dyson solution graph. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The signal cancels from each coordinate integral equation, giving a
classical derivative at every time in the open solution interval. -/
theorem DysonPathOn.hasDerivAt_sub_signal {n : ℕ} {T : ℝ} {B x : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (i : Fin n) :
    HasDerivAt (fun v => x v i-B v i) (dysonRepulsion (x t) i) t := by
  let f := fun v => dysonRepulsion (x v) i
  have hc : ContinuousOn f (Icc (0 : ℝ) T) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_dysonRepulsion_coordinate (continuousOn_iff_continuous_restrict.1 hx.continuousOn)
      (fun v => hx.strictMono v v.property) i
  have hN := Icc_mem_nhds ht.1 ht.2
  have hLocal := (hc t (Ioo_subset_Icc_self ht)).continuousAt hN
  have hInt := (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hMeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (hc.mono Ioo_subset_Icc_self) t ht
  have hD := (intervalIntegral.integral_hasDerivAt_right hInt hMeas hLocal).const_add (x 0 i)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hN] with v hv
  dsimp only [f]
  rw [hx.integral_eq v hv i]
  ring

/-- The actual ordered Dyson path has a gap-independent modulus on a
cell whenever its additive driving signal has the prescribed modulus. -/
theorem DysonPathOn.abs_coordinate_sub_le_of_cellSignal
    {n : ℕ} (hn : 0 < n) {T : ℝ} {B x : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hB : ContinuousOn B (Icc (0 : ℝ) T))
    {s t A : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hA : 0 ≤ A)
    (hSmall : ∀ u ∈ Icc s t, ∀ i, |B u i-B s i| ≤ A) (i : Fin n) :
    |x t i-x s i| ≤ Real.sqrt (4*(n : ℝ)^3*A^2+(n : ℝ)*(t-s))+(2*(n : ℝ)+1)*A := by
  let B' := fun u : ℝ => B u-B s
  have hSub : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs ht
  have hC : ContinuousOn B' (Icc s t) := (hB.mono hSub).sub continuousOn_const
  have hZero : B' s = 0 := sub_self _
  apply abs_dysonCoordinate_sub_le_of_bounded_cellSignal hn hst hA (hx.continuousOn.mono hSub) hC
    (fun u hu => hx.strictMono u (hSub hu)) hZero hSmall _ i
  intro u hu j
  have hu' : u ∈ Ioo 0 T := ⟨hs.trans_lt hu.1,hu.2.trans_le ht⟩
  have hD := (hx.hasDerivAt_sub_signal hu' j).add_const (B s j)
  have he : (fun v => x v j-B' v j) = fun v => (x v j-B v j)+B s j := by
    funext v
    simp only [B',Pi.sub_apply]
    ring
  rw [he]
  exact hD

end LevyProbe
