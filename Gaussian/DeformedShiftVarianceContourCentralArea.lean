module

public import Gaussian.DeformedShiftVarianceContourCentralQuadrant
public import Gaussian.DeformedShiftVarianceContourFullSupport
public import Gaussian.LSYDeformedNativeProfileScales

/-! Restricting both spectral coordinates to the native central rectangle
changes the true complex covariance area by a polynomially small term. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function
open scoped NNReal Topology

namespace LevyProbe

/-- The signed central two-variable region used by the native stochastic contours. -/
def deformedShiftVarianceContourCentralRegion (q ε h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-q) q ∧ ε ≤ |p.2| ∧ |p.2| ≤ h}

private theorem norm_sum_bool₂_le_four {X : Bool → Bool → ℂ} {C : ℝ}
    (h : ∀ s q, ‖X s q‖ ≤ C) : ‖∑ s : Bool, ∑ q : Bool, X s q‖ ≤ 4*C := by
  simp only [Fintype.sum_bool]
  calc
    _ ≤ (‖X true true‖+‖X true false‖)+(‖X false true‖+‖X false false‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (C+C)+(C+C) := add_le_add (add_le_add (h _ _) (h _ _)) (add_le_add (h _ _) (h _ _))
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem exists_norm_deformedShiftVarianceContourAreaPair_growing_sub_central_le
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ C > (0:ℝ), ∀ {n : ℕ}, 0 < n → ∀ (u : UpperEntries n) {t : ℝ}, 0 < t →
      ∀ (time cutoff : ℝ≥0) (r : ℝ) {R q ε h : ℝ},
        0 < time → time ≤ 1 → time ≤ cutoff → (time:ℝ) ≤ r →
        0 < R → 1 ≤ (density:ℝ)*R → 0 < q → 2*r/(density:ℝ) < q → q < R →
        0 < ε → ε ≤ h → h < R → 4*Real.sqrt t ≤ h → Real.sqrt t ≤ R/8 →
        (∀ j, |eigenvalue u j| ≤ R/8) →
        let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
        let χ := scaledShiftCutoff R
        let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
        let S' := deformedShiftVarianceContourCentralRegion q ε h
        let K := deformedShiftVarianceContourActual u t
        ‖deformedShiftVarianceContourAreaPair f f χ S S K -
          deformedShiftVarianceContourAreaPair f f χ S' S' K‖ ≤ C*Real.sqrt t/h := by
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨540*B^2,by positivity,?_⟩
  intro n hn u t ht time cutoff r R q ε h htime htime₁ hcut hr hR hρR hq hSep hqR
    hε hεh hhR hSmall hSmallR hSpect f χ S S' K
  let D := deformedShiftVarianceContourStrip (-(3*R)) (3*R) ε (2*R)
  let D' := deformedShiftVarianceContourStrip (-q) q ε h
  let U := D true ∪ D false
  let V := D' true ∪ D' false
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hX : ∀ x, 2*r/(density:ℝ) < |x| → |x| < R →
      deriv f x=0 ∧ deriv (deriv f) x=0 := by
    intro x hL hU
    obtain ⟨hf,hfc,_,_,_,hF,_,hGap,_⟩ := hTest time cutoff r R htime htime₁ hcut hr hR hρR
    have hNeigh : deriv f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hL),
        continuous_abs.continuousAt.eventually (Iio_mem_nhds hU)] with y hyL hyU
      exact hGap y hyU (by rw [mul_comm (density:ℝ) |y|]; exact (div_lt_iff₀ hρ₀).mp hyL)
    exact ⟨hNeigh.eq_of_nhds,hNeigh.deriv_eq.trans (deriv_const x 0)⟩
  obtain ⟨hf,hfc,_,_,_,hF,_,_⟩ := hTest time cutoff r R htime htime₁ hcut hr hR hρR
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf₃ : ContDiff ℝ 3 f := hf.of_le (by simp)
  have hχ₁ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
  have hgI : Integrable (deriv f) :=
    (contDiff_infty_iff_deriv.mp hf).2.continuous.integrable_of_hasCompactSupport hfc.deriv
  have ha : f (-(3*R))=0 ∧ deriv f (-(3*R))=0 ∧ deriv (deriv f) (-(3*R))=0 :=
    deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
      time density cutoff r hR (x:=-(3*R)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith only [hR])
  have hb : f (3*R)=0 ∧ deriv f (3*R)=0 ∧ deriv (deriv f) (3*R)=0 :=
    deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
      time density cutoff r hR (x:=3*R) (by rw [abs_of_nonneg (by positivity)]; linarith only [hR])
  have hc := hX (-q) (by simpa [abs_of_pos hq] using hSep) (by simpa [abs_of_pos hq] using hqR)
  have hd := hX q (by simpa [abs_of_pos hq] using hSep) (by simpa [abs_of_pos hq] using hqR)
  have hBdry (x : ℝ) (hx : deriv f x=0 ∧ deriv (deriv f) x=0) :
      ∀ y, ε ≤ |y| → |y| ≤ h → helfferDbarTwice f χ x y=0 := by
    intro y hy hy'
    have hE := eventuallyEq_one_scaledShiftCutoff hR (hy'.trans_lt hhR)
    have hχ' : deriv χ y=0 := hE.deriv_eq.trans (deriv_const y 1)
    simp [helfferDbarTwice,hχ',hx.2]
  have hS : deformedShiftVarianceContourAreaPair f f χ S S K =
      deformedShiftVarianceContourAreaPair f f χ U U K :=
    deformedShiftVarianceContourAreaPair_growing_eq_full_support time density cutoff r hR hε K
  have hS' : S' = V := by
    ext p
    exact (mem_deformedShiftVarianceContourStrip_union_iff hε p).symm
  have hK := continuousOn_uncurry_deformedShiftVarianceContourActual hn u ht
  have hPairs (s q' : Bool) :
      ‖deformedShiftVarianceContourAreaPair f f χ (D s) (D q') K-
        deformedShiftVarianceContourAreaPair f f χ (D' s) (D' q') K‖ ≤
        (135*Real.sqrt t/h)*(∫ x, |deriv f x|)^2 := by
    apply norm_deformedShiftVarianceContourAreaPair_sub_central_quadrant_le hn u ht hf₃ hgI hχ₁
      (by linarith only [hR]) (by linarith only [hq])
      (fun x hx => ⟨by linarith only [hx.1,hqR,hR],by linarith only [hx.2,hqR,hR]⟩)
      hε hεh (by linarith only [hhR,hR]) hhR.le hSmall hSmallR hSpect
      (fun y => by rw [abs_of_nonneg (scaledShiftCutoff_mem_Icc R y).1]; exact (scaledShiftCutoff_mem_Icc R y).2)
      (scaledShiftCutoff_eq_zero hR (by rw [abs_of_nonneg (by positivity)]))
      (scaledShiftCutoff_eq_zero hR (by rw [abs_neg,abs_of_nonneg (by positivity)]))
      (fun y _ _ => by simp [helfferDbarTwice,ha.1,ha.2.1,ha.2.2])
      (fun y _ _ => by simp [helfferDbarTwice,hb.1,hb.2.1,hb.2.2])
      (hBdry _ hc) (hBdry _ hd) ha.2 hb.2 hc hd _ s q'
    intro x hx hx'
    by_contra! hFar
    have hOut : q < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    exact hx' (hX x (hSep.trans hOut) hFar).1
  have hU : deformedShiftVarianceContourAreaPair f f χ U U K =
      ∑ s : Bool, ∑ q : Bool, deformedShiftVarianceContourAreaPair f f χ (D s) (D q) K :=
    deformedShiftVarianceContourAreaPair_union_eq_sum hf₂ hf₂ hχ₁ hε hK
  have hV : deformedShiftVarianceContourAreaPair f f χ V V K =
      ∑ s : Bool, ∑ q : Bool, deformedShiftVarianceContourAreaPair f f χ (D' s) (D' q) K :=
    deformedShiftVarianceContourAreaPair_union_eq_sum hf₂ hf₂ hχ₁ hε hK
  rw [hS,hS',hU,hV,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ 4*((135*Real.sqrt t/h)*(∫ x, |deriv f x|)^2) := norm_sum_bool₂_le_four hPairs
    _ ≤ 4*((135*Real.sqrt t/h)*B^2) := by
      have hh : 0 < h := hε.trans_le hεh
      gcongr
    _ = _ := by ring

end LevyProbe
