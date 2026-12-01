module

public import Limiting.BoundaryContinuity
import Limiting.ScalarHolomorphic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! A compact spectral window has uniform positive scalar imaginary bounds. -/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace LevyProbe

private theorem exists_pos_lim_im_stieltjes {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (z : ℂ) (hz : 0 ≤ z.im) : ∃ b > (0 : ℝ),
      Tendsto (fun w : ℂ => (stieltjes α w).im) (𝓝[{w : ℂ | 0 < w.im}] z) (𝓝 b) := by
  rcases lt_or_eq_of_le hz with hz₀ | hz₀
  · refine ⟨_, im_stieltjes_pos hα hα₂ hz₀, ?_⟩
    exact (Complex.continuous_im.continuousAt.comp
      (differentiableAt_stieltjes hα hα₂ hz₀).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
  · have hz' : z = (z.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [← hz₀]
    rw [hz']
    have h := positive_boundary_real (E := z.re) hα hα₂
    refine ⟨density α z.re * Real.pi, mul_pos h.1 Real.pi_pos, ?_⟩
    have hLimit := h.2.mul_const Real.pi
    exact hLimit.congr (fun w => div_mul_cancel₀ _ Real.pi_ne_zero)

/-- The ordinary upper-half-plane scalar transform has both uniform
imaginary bounds throughout any compact subset of the closed half-plane. -/
theorem uniform_im_stieltjes_on_compact {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {K : Set ℂ} (hK : IsCompact K) (hIm : ∀ z ∈ K, 0 ≤ z.im) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ z ∈ K, 0 < z.im → c ≤ (stieltjes α z).im ∧ (stieltjes α z).im ≤ C := by
  let A (T : Set ℂ) : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ z ∈ T, 0 < z.im → c ≤ (stieltjes α z).im ∧ (stieltjes α z).im ≤ C
  change A K
  refine IsCompact.induction_on (p := A) hK ?_ ?_ ?_ ?_
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    exact fun z hz => (Set.notMem_empty z hz).elim
  · intro S T hST hT
    obtain ⟨c,C,hc,hC,h⟩ := hT
    exact ⟨c,C,hc,hC, fun z hz => h z (hST hz)⟩
  · intro S T hS hT
    obtain ⟨c₁,C₁,hc₁,hC₁,h₁⟩ := hS
    obtain ⟨c₂,C₂,hc₂,hC₂,h₂⟩ := hT
    refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, hC₁.trans_le (le_max_left _ _), ?_⟩
    intro z hz hη
    rcases hz with hz | hz
    · exact ⟨(min_le_left _ _).trans (h₁ z hz hη).1, (h₁ z hz hη).2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans (h₂ z hz hη).1, (h₂ z hz hη).2.trans (le_max_right _ _)⟩
  · intro z hz
    obtain ⟨b,hb,ht⟩ := exists_pos_lim_im_stieltjes hα hα₂ z (hIm z hz)
    have hMid : b ∈ Ioo (b/2) (2*b) := ⟨by linarith,by linarith⟩
    have he := ht.eventually (Ioo_mem_nhds hMid.1 hMid.2)
    let U : Set ℂ := {w : ℂ | 0 < w.im → (stieltjes α w).im ∈ Ioo (b/2) (2*b)}
    have hU : U ∈ 𝓝 z := eventually_nhdsWithin_iff.1 he
    refine ⟨U, nhdsWithin_le_nhds hU, b/2, 2*b, by positivity, by positivity, ?_⟩
    intro w hw hwi
    exact ⟨(hw hwi).1.le,(hw hwi).2.le⟩

/-- Uniform trace bounds in the bulk bootstrap corridor, before imposing
the trace condition on the finite matrix. -/
theorem bulk_corridor_im_stieltjes_bounds {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (lo hi H : ℝ) (hH : 0 ≤ H) : ∃ ε > (0 : ℝ), ∀ E ∈ Icc lo hi, ∀ η ∈ Ioc 0 H,
      2*ε ≤ (stieltjes α ((E : ℂ)+Complex.I*(η : ℂ))).im ∧
      (stieltjes α ((E : ℂ)+Complex.I*(η : ℂ))).im ≤ (2*ε)⁻¹ := by
  let f : ℝ × ℝ → ℂ := fun a => (a.1 : ℂ)+Complex.I*(a.2 : ℂ)
  let K := f '' (Icc lo hi ×ˢ Icc 0 H)
  have hf : Continuous f := by unfold f; fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hf
  have hIm : ∀ z ∈ K, 0 ≤ z.im := by
    rintro z ⟨a,ha,rfl⟩
    simpa [f] using ha.2.1
  obtain ⟨c,C,hc,hC,h⟩ := uniform_im_stieltjes_on_compact hα hα₂ hK hIm
  let ε := min c C⁻¹ / 2
  have hε : 0 < ε := div_pos (lt_min hc (inv_pos.mpr hC)) (by norm_num)
  refine ⟨ε,hε,?_⟩
  intro E hE η hη
  have hL : 2*ε ≤ c := by dsimp [ε]; linarith [min_le_left c C⁻¹]
  have hU : 2*ε ≤ C⁻¹ := by dsimp [ε]; linarith [min_le_right c C⁻¹]
  have hUpper : C ≤ (2*ε)⁻¹ := by
    rw [← inv_inv C]
    exact (inv_le_inv₀ (inv_pos.mpr hC) (by positivity)).2 hU
  have hz : f (E,η) ∈ K := ⟨(E,η),⟨hE,hη.1.le,hη.2⟩,rfl⟩
  have hη₀ : 0 < (f (E,η)).im := by simpa [f] using hη.1
  exact ⟨hL.trans (h _ hz hη₀).1, (h _ hz hη₀).2.trans hUpper⟩

/-- The fixed point has a common continuity modulus in the physical
half-plane on every compact closed spectral window. -/
theorem uniform_fixedPoint_on_compact {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {K : Set ℂ} (hK : IsCompact K) (hIm : ∀ z ∈ K, 0 ≤ z.im)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z ∈ K, ∀ w ∈ K, 0 < z.im → 0 < w.im →
      ‖z-w‖ < δ → ‖fixedPoint α z-fixedPoint α w‖ < ε := by
  have hLocal (z : K) : ∃ a : ℂ, ∃ r > 0,
      ∀ v ∈ ball (z : ℂ) r, 0 < v.im → dist (fixedPoint α v) a < ε/2 := by
    have hlim : ∃ a : ℂ,
        Tendsto (fixedPoint α) (𝓝[{v : ℂ | 0 < v.im}] (z : ℂ)) (𝓝 a) := by
      rcases lt_or_eq_of_le (hIm z z.2) with hz | hz
      · exact ⟨_, (differentiableAt_fixedPoint hα hα₂ hz).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds⟩
      · have he : (z : ℂ) = ((z : ℂ).re : ℂ) := by
          apply Complex.ext
          · simp
          · simp [← hz]
        rw [he]
        obtain ⟨a,_,_,ha⟩ := fixedPoint_tendsto_real hα hα₂ (z : ℂ).re
        exact ⟨a,ha⟩
    obtain ⟨a,ha⟩ := hlim
    have ht := ha.eventually (ball_mem_nhds a (half_pos hε))
    have hh : {v : ℂ | 0 < v.im → dist (fixedPoint α v) a < ε/2} ∈ 𝓝 (z : ℂ) :=
      eventually_nhdsWithin_iff.1 ht
    obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.1 hh
    exact ⟨a,r,hr, fun v hv => hrb hv⟩
  choose a r hr hab using hLocal
  let U (z : K) := ball (z : ℂ) (r z)
  have hCover : K ⊆ ⋃ z, U z := by
    intro z hz
    exact mem_iUnion.2 ⟨⟨z,hz⟩, mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨δ,hδ,hδcover⟩ := lebesgue_number_lemma_of_metric hK (fun z : K => isOpen_ball) hCover
  refine ⟨δ,hδ,?_⟩
  intro z hz w hw hzη hwη hzw
  obtain ⟨i,hi⟩ := hδcover z hz
  have h₁ := hab i z (hi (mem_ball_self hδ)) hzη
  have h₂ := hab i w (hi (by simpa only [mem_ball, dist_comm w z, dist_eq_norm] using hzw)) hwη
  rw [← dist_eq_norm]
  have hTri := dist_triangle (fixedPoint α z) (a i) (fixedPoint α w)
  rw [dist_comm (a i)] at hTri
  linarith only [hTri,h₁,h₂]

end LevyProbe
