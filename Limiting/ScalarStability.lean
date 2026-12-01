module

public import Limiting.ScalarHolomorphic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform invertibility of the scalar fixed-point residual down to the real axis. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Real Topology

namespace LevyProbe

/-- `ywestimate`: on any bounded spectral window the distance to the physical fixed point
is bounded by a constant times the scalar residual, within a common neighborhood. -/
theorem uniform_phi_residual_bound {α B : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hB : 0 < B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z w : ℂ, 0 < z.im → ‖z‖ ≤ B →
      ‖w - fixedPoint α z‖ ≤ r → ‖w - fixedPoint α z‖ ≤ C * ‖w - phi α z w‖ := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  obtain ⟨c, M, hc, hM, hBounds⟩ := fixedPoint_norm_bounds hα hα₂ hB.le
  let T := closedBall (0 : ℂ) B ∩ {z : ℂ | 0 ≤ z.im}
  let A := ({w : ℂ | sector p w} ∩ {w : ℂ | c ≤ ‖w‖}) ∩ closedBall 0 M
  have hT : IsCompact T := (isCompact_closedBall 0 B).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hA : IsCompact A := (isCompact_closedBall 0 M).inter_left
    ((isClosed_sector hp hp₁).inter (isClosed_le continuous_const continuous_norm))
  have hyA (z : ℂ) (hz : 0 < z.im) (hzB : ‖z‖ ≤ B) : fixedPoint α z ∈ A := by
    have h := hBounds z hz hzB
    exact ⟨⟨(fixedPoint_spec hα hα₂ hz).1, h.1⟩, by simpa [mem_closedBall, dist_zero_right] using h.2⟩
  let z₀ : ℂ := Complex.I * ((B / 2 : ℝ) : ℂ)
  have hzi : 0 < z₀.im := by simpa [z₀] using half_pos hB
  have hzB : ‖z₀‖ ≤ B := by
    change ‖Complex.I * ((B / 2 : ℝ) : ℂ)‖ ≤ B
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg (half_pos hB).le]
    linarith
  have hAne : A.Nonempty := ⟨fixedPoint α z₀, hyA z₀ hzi hzB⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hA.exists_isMinOn hAne Complex.continuous_re.continuousOn
  let b := w₀.re
  have hwRe (w : ℂ) (hw : w ∈ A) : 0 < w.re :=
    sector_re_pos_of_ne_zero hp hp₁ hw.1.1 (norm_pos_iff.mp (hc.trans_le hw.1.2))
  have hb : 0 < b := hwRe _ hw₀
  have hRe (w : ℂ) (hw : w ∈ A) : b ≤ w.re := hmin hw
  let S := T ×ˢ A
  have hS : IsCompact S := hT.prod hA
  let F (v : ℂ × ℂ) := v.2 - phi α v.1 v.2
  have hF : ContinuousOn F S := by
    unfold F
    simp only [phi_eq_laplaceMoment]
    refine continuous_snd.continuousOn.sub (ContinuousOn.div_const ?_ _)
    exact (continuousOn_laplaceMoment hp hp₁ (by linarith) le_rfl hb.le (.inr hb)).mono
      (fun v hv => ⟨hv.1.2, hRe _ hv.2⟩)
  let G := S ∩ F ⁻¹' ({0} : Set ℂ)
  have hG : IsCompact G := hS.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left
  have hGraph (z : ℂ) (hz : 0 < z.im) (hzB : ‖z‖ ≤ B) : (z, fixedPoint α z) ∈ G := by
    refine ⟨⟨⟨by simpa [mem_closedBall, dist_zero_right] using hzB, hz.le⟩, hyA z hz hzB⟩, ?_⟩
    change fixedPoint α z - phi α z (fixedPoint α z) = 0
    rw [(fixedPoint_spec hα hα₂ hz).2, sub_self]
  have hGne : G.Nonempty := ⟨(z₀, fixedPoint α z₀), hGraph z₀ hzi hzB⟩
  let D (v : ℂ × ℂ) := 1 - phiDerivativeW α v.1 v.2
  have hD : ContinuousOn D G :=
    continuousOn_const.sub ((continuousOn_phiDerivativeW hα hα₂ hb).mono
      (fun v hv => ⟨hv.1.1.2, hRe _ hv.1.2⟩))
  obtain ⟨v₀, hv₀, hDMin⟩ := hG.exists_isMinOn hGne hD.norm
  let ρ := ‖D v₀‖
  have hρ : 0 < ρ := by
    have hClosed := hv₀.1.2.1.1
    have hw₀ne := norm_pos_iff.mp (hc.trans_le hv₀.1.2.1.2)
    have hfix : phi α v₀.1 v₀.2 = v₀.2 := (sub_eq_zero.mp hv₀.2).symm
    have hInt : sectorInterior p v₀.2 := by
      have hzi₀ : 0 ≤ v₀.1.im := hv₀.1.1.2
      rcases hzi₀.eq_or_lt with hz | hz
      · have hz₀ : v₀.1 = (v₀.1.re : ℂ) := Complex.ext (by simp) (by simpa using hz.symm)
        rw [hz₀] at hfix
        exact sectorInterior_of_real_fixedPoint hα hα₂ hClosed hw₀ne hfix
      · exact hfix ▸ sectorInterior_phi hα hα₂ hz hClosed
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (phiDerivativeW_ne_one hα hα₂ hv₀.1.1.2 hInt hfix)))
  let V := T ×ˢ (closedBall (0 : ℂ) (M + 1) ∩ {w : ℂ | b / 2 ≤ w.re})
  have hV : IsCompact V := hT.prod ((isCompact_closedBall 0 (M + 1)).inter_right
    (isClosed_le continuous_const Complex.continuous_re))
  have hPhiD : UniformContinuousOn (fun v : ℂ × ℂ => phiDerivativeW α v.1 v.2) V :=
    hV.uniformContinuousOn_of_continuous ((continuousOn_phiDerivativeW hα hα₂ (half_pos hb)).mono
      (fun v hv => ⟨hv.1.2, hv.2.2⟩))
  obtain ⟨δ, hδ, hδD⟩ := Metric.uniformContinuousOn_iff.mp hPhiD (ρ / 2) (half_pos hρ)
  let r := min (b / 2) (min 1 (δ / 2))
  have hr : 0 < r := lt_min (half_pos hb) (lt_min zero_lt_one (half_pos hδ))
  have hrB : r ≤ b / 2 := min_le_left _ _
  have hrOne : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  refine ⟨r, 2 / ρ, hr, div_pos (by norm_num) hρ, ?_⟩
  intro z w hz hzB hw
  let y := fixedPoint α z
  have hYfix : phi α z y = y := (fixedPoint_spec hα hα₂ hz).2
  have hy : y ∈ A := hyA z hz hzB
  have hZ : z ∈ T := ⟨by simpa [mem_closedBall, dist_zero_right] using hzB, hz.le⟩
  let W := closedBall y r
  have hwW : w ∈ W := by simpa [W, dist_eq_norm] using hw
  have hyW : y ∈ W := mem_closedBall_self hr.le
  have hWV (u : ℂ) (hu : u ∈ W) : (z, u) ∈ V := by
    have hdist : ‖u - y‖ ≤ r := by simpa [W, dist_eq_norm] using hu
    have hyNorm : ‖y‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hy.2
    have hUL : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by
      have h := norm_add_le (u - y) y
      rwa [sub_add_cancel] at h
    have hReDiff := Complex.re_le_norm (y - u)
    rw [Complex.sub_re, norm_sub_rev] at hReDiff
    refine ⟨hZ, ⟨?_, ?_⟩⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith
    · change b / 2 ≤ u.re
      linarith [hRe y hy]
  have hNear (u : ℂ) (hu : u ∈ W) :
      ‖phiDerivativeW α z y - phiDerivativeW α z u‖ ≤ ρ / 2 := by
    have hdist : dist (z, y) (z, u) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ, (by simpa only [dist_comm y u] using mem_closedBall.mp hu : dist y u ≤ r).trans_lt hrδ⟩
    exact (by simpa only [dist_eq_norm] using (hδD (z, y) (hWV y hyW) (z, u) (hWV u hu) hdist).le)
  let d := D (z, y)
  let g (u : ℂ) := u - phi α z u - d * (u - y)
  have hDeriv (u : ℂ) (hu : u ∈ W) :
      HasDerivWithinAt g (phiDerivativeW α z y - phiDerivativeW α z u) W u := by
    have huRe : 0 < u.re := (half_pos hb).trans_le (hWV u hu).2.2
    have hφ : HasDerivAt (phi α z) (phiDerivativeW α z u) u :=
      hasDerivAt_phi_of_nonneg hα hα₂ hz.le huRe
    have hh := ((hasDerivAt_id u).sub hφ).sub (((hasDerivAt_id u).sub_const y).const_mul d)
    apply HasDerivAt.hasDerivWithinAt
    refine hh.congr_deriv ?_
    simp only [d, D, mul_one]
    ring
  have hDifference := (convex_closedBall y r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hNear hyW hwW
  have hGy : g y = 0 := by simp [g, hYfix]
  rw [hGy, sub_zero] at hDifference
  have hNorm : ‖d * (w - y)‖ ≤ ‖w - phi α z w‖ + ‖g w‖ := by
    have hg : d * (w - y) = w - phi α z w - g w := by unfold g; ring
    rw [hg]
    exact norm_sub_le _ _
  have hdρ : ρ ≤ ‖d‖ := hDMin (hGraph z hz hzB)
  rw [norm_mul] at hNorm
  have hReal : ρ / 2 * ‖w - y‖ ≤ ‖w - phi α z w‖ := by
    linarith [mul_le_mul_of_nonneg_right hdρ (norm_nonneg (w - y))]
  calc
    ‖w - y‖ ≤ ‖w - phi α z w‖ / (ρ / 2) := (le_div_iff₀ (half_pos hρ)).mpr (by simpa [mul_comm] using hReal)
    _ = (2 / ρ) * ‖w - phi α z w‖ := by ring

end LevyProbe
