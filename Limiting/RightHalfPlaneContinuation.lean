module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences

/-! Propagation of a pointwise zero limit down the positive imaginary-height axis. -/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace LevyProbe

/-- Uniform bounds and equicontinuity on right half-planes let a holomorphic
sequence's zero limit on the large positive real axis determine its limit at
each positive real point. -/
theorem tendsto_zero_of_rightHalfPlane_realTail (F : ℕ → ℂ → ℂ) (R : ℝ)
    (hHol : ∀ n, DifferentiableOn ℂ (F n) {z | 0 < z.re})
    (hControl : ∀ b > 0, ∃ M : ℝ, ∃ K : ℝ≥0, ∀ n,
      (∀ z : ℂ, b ≤ z.re → ‖F n z‖ ≤ M) ∧
        LipschitzOnWith K (F n) {z | b ≤ z.re})
    (hTail : ∀ t : ℝ, R < t → Tendsto (fun n => F n (t : ℂ)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => F n (η : ℂ)) atTop (𝓝 0) := by
  classical
  let c := max η R + 1
  have hηc : η < c := (le_max_left η R).trans_lt (lt_add_one _)
  have hRc : R < c := (le_max_right η R).trans_lt (lt_add_one _)
  let r := c-η/2
  have hr : 0 < r := by dsimp [r]; linarith
  let D := closedBall (c : ℂ) r
  let U := ball (c : ℂ) r
  have hUD : U ⊆ D := ball_subset_closedBall
  have hD (z : ℂ) (hz : z ∈ D) : η/2 ≤ z.re := by
    have hnorm : ‖z-(c : ℂ)‖ ≤ r := by simpa [D,dist_eq_norm] using hz
    have hRe := (neg_le_abs (z-(c:ℂ)).re).trans ((Complex.abs_re_le_norm _).trans hnorm)
    simp only [Complex.sub_re,Complex.ofReal_re] at hRe
    dsimp [r] at hRe
    linarith
  have hPos : D ⊆ {z : ℂ | 0 < z.re} := fun z hz => (half_pos hη).trans_le (hD z hz)
  have hηU : (η : ℂ) ∈ U := by
    change dist (η : ℂ) (c : ℂ) < r
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq,abs_of_neg (sub_neg.mpr hηc)]
    dsimp [r]
    linarith
  obtain ⟨M,K,hK⟩ := hControl (η/2) (half_pos hη)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hLip (n : ℕ) : LipschitzWith K (fun z : D => F n z) :=
    LipschitzOnWith.to_restrict ((hK n).2.mono fun z hz => hD z hz)
  let G (n : ℕ) : BoundedContinuousFunction D ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => F n z,(hLip n).continuous⟩
  have hBound (g : BoundedContinuousFunction D ℂ) (z : D) (hg : g ∈ range G) : g z ∈ closedBall 0 M := by
    obtain ⟨n,rfl⟩ := hg
    simpa [G,dist_zero_right] using (hK n).1 z (hD z z.property)
  have hEq : Equicontinuous (fun g : range G => ((g : BoundedContinuousFunction D ℂ) : D → ℂ)) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (K:ℝ)*t) ?_ _ ?_
    · simpa using (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun t : ℝ => (K:ℝ)*t) (𝓝 0) (𝓝 ((K:ℝ)*0)))
    · rintro x y ⟨g,⟨n,rfl⟩⟩
      exact (hLip n).dist_le_mul x y
  have hCompact := BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) M)
    (isCompact_closedBall _ _) (range G) hBound hEq
  by_contra hBad
  have hFrequently : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ dist (F n (η:ℂ)) 0 := by
    simpa only [Metric.tendsto_nhds,not_forall,not_eventually,not_lt,exists_prop] using hBad
  obtain ⟨ε,hε,hFrequently⟩ := hFrequently
  obtain ⟨u,hu,hBadSub⟩ := extraction_of_frequently_atTop hFrequently
  obtain ⟨g,_,v,hv,hvG⟩ := hCompact.tendsto_subseq
    (x := fun n => G (u n)) (fun n => subset_closure ⟨u n,rfl⟩)
  let a (n : ℕ) := u (v n)
  have ha : Tendsto a atTop atTop := hu.tendsto_atTop.comp hv.tendsto_atTop
  let f (z : ℂ) : ℂ := if hz : z ∈ D then g ⟨z,hz⟩ else 0
  have hUnif : TendstoUniformlyOn (fun n => F (a n)) f atTop D := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hf : f ∘ ((↑) : D → ℂ) = ⇑g := by
      funext x
      simp [f,x.property]
    rw [hf]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hvG
  have hHolF : AnalyticOnNhd ℂ f U := by
    have h := hUnif.tendstoLocallyUniformlyOn.mono hUD
    exact (h.differentiableOn (.of_forall fun n => (hHol (a n)).mono (hUD.trans hPos))
      isOpen_ball).analyticOnNhd isOpen_ball
  have hZero (t : ℝ) (ht : R < t) (htU : (t:ℂ) ∈ U) : f (t:ℂ) = 0 :=
    tendsto_nhds_unique (hUnif.tendsto_at (hUD htU)) ((hTail t ht).comp ha)
  have hCenter : (c:ℂ) ∈ U := mem_ball_self hr
  have hAcc : (c:ℂ) ∈ closure ({z : ℂ | f z = 0} \ {(c:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro d hd
    let q := min d r / 2
    have hq : 0 < q := half_pos (lt_min hd hr)
    have hqd : q < d := by
      dsimp [q]
      linarith [min_le_left d r]
    have hqr : q < r := by
      dsimp [q]
      linarith [min_le_right d r]
    have htR : R < c+q := by linarith
    have hDist : dist ((c+q:ℝ):ℂ) (c:ℂ) = q := by
      rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c+q-c=q by ring,abs_of_pos hq]
    have hpU : ((c+q:ℝ):ℂ) ∈ U := by
      change dist ((c+q:ℝ):ℂ) (c:ℂ) < r
      rwa [hDist]
    refine ⟨((c+q:ℝ):ℂ),⟨hZero _ htR hpU,?_⟩,?_⟩
    · intro he
      have he' : ((c+q:ℝ):ℂ) = (c:ℂ) := he
      have : q = 0 := hDist.symm.trans (by rw [he',dist_self])
      exact hq.ne' this
    · rw [dist_comm,hDist]
      exact hqd
  have hFZero := hHolF.eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball (c:ℂ) r).isPreconnected hCenter hAcc hηU
  have hLim : Tendsto (fun n => dist (F (a n) (η:ℂ)) 0) atTop (𝓝 0) := by
    simpa [hFZero,dist_zero_right] using (hUnif.tendsto_at (hUD hηU)).norm
  have he := hLim.eventually (Iio_mem_nhds hε)
  exact (he.and (.of_forall fun n => hBadSub (v n))).exists.elim fun n hn =>
    (not_lt_of_ge hn.2 hn.1)

end LevyProbe
