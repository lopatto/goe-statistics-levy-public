module

public import Gaussian.DeformedShiftVarianceContourAreaUnion
public import Gaussian.DeformedShiftVarianceContourGrowingHeatTest

/-! The retained full-plane stochastic area has exactly the covariance
of the compact signed rectangles. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

theorem mem_deformedShiftVarianceContourStrip_union_iff {a b ε H : ℝ} (hε : 0 < ε)
    (p : ℝ × ℝ) :
    p ∈ deformedShiftVarianceContourStrip a b ε H true ∪
      deformedShiftVarianceContourStrip a b ε H false ↔
      p.1 ∈ Icc a b ∧ ε ≤ |p.2| ∧ |p.2| ≤ H := by
  constructor
  · rintro (h | h)
    · have h' : ε ≤ p.2 ∧ p.2 ≤ H := h.2
      rw [abs_of_nonneg (hε.le.trans h'.1)]
      exact ⟨h.1,h'⟩
    · have h' : -H ≤ p.2 ∧ p.2 ≤ -ε := h.2
      rw [abs_of_nonpos (h'.2.trans (neg_nonpos.mpr hε.le))]
      exact ⟨h.1,by linarith only [h'.2],by linarith only [h'.1]⟩
  · rintro ⟨hx,hε',hH⟩
    rcases le_or_gt 0 p.2 with hp | hp
    · rw [abs_of_nonneg hp] at hε' hH
      exact Or.inl ⟨hx,hε',hH⟩
    · rw [abs_of_neg hp] at hε' hH
      exact Or.inr ⟨hx,by linarith only [hH],by linarith only [hε']⟩

theorem deformedShiftVarianceContourVariance_growing_eq_full_area
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 (deformedShiftGrowingRawHeatProfileTest time density cutoff r R)) :
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R) =
      (1/(2*Real.pi^2))*
        (deformedShiftVarianceContourAreaPair f f χ S S (deformedShiftVarianceContourActual u t)).re := by
  intro f χ S
  let D := deformedShiftVarianceContourStrip (-(3*R)) (3*R) ε (2*R)
  let U := D true ∪ D false
  let A (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let K := deformedShiftVarianceContourActual u t
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by norm_num)
  have hU : U ⊆ S := fun p hp => (mem_deformedShiftVarianceContourStrip_union_iff hε p).mp hp |>.2.1
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have hA (p : ℝ × ℝ) (hp : p ∈ S \ U) : A p=0 := by
    have hN : ¬(p.1 ∈ Icc (-(3*R)) (3*R) ∧ |p.2| ≤ 2*R) :=
      fun h => hp.2 ((mem_deformedShiftVarianceContourStrip_union_iff hε p).mpr ⟨h.1,hp.1,h.2⟩)
    by_cases hx : p.1 ∈ Icc (-(3*R)) (3*R)
    · have hY : 2*R < |p.2| := lt_of_not_ge (fun h => hN ⟨hx,h⟩)
      have hE := eventuallyEq_zero_scaledShiftCutoff hR hY
      have h₀ : χ p.2=0 := hE.eq_of_nhds
      have h₁ : deriv χ p.2=0 := hE.deriv_eq.trans (deriv_const p.2 0)
      simp [A,helfferDbarTwice,h₀,h₁]
    · have hX : 3*R < |p.1| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      obtain ⟨h₀,h₁,h₂⟩ := deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
        time density cutoff r hR ((by linarith only [hR] : 2*R ≤ 3*R).trans_lt hX)
      change f p.1 = 0 at h₀
      change deriv f p.1 = 0 at h₁
      change deriv (deriv f) p.1 = 0 at h₂
      simp [A,helfferDbarTwice,h₀,h₁,h₂]
  have hPair : deformedShiftVarianceContourAreaPair f f χ S S K =
      deformedShiftVarianceContourAreaPair f f χ U U K := by
    have hOne (p : ℝ × ℝ) :
        (∫ q in S, A p*A q*K (z p) (z q)) = ∫ q in U, A p*A q*K (z p) (z q) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hU
      intro q hq
      rw [hA q hq,mul_zero,zero_mul]
    unfold deformedShiftVarianceContourAreaPair
    change (∫ p in S, ∫ q in S, A p*A q*K (z p) (z q)) =
      ∫ p in U, ∫ q in U, A p*A q*K (z p) (z q)
    simp_rw [hOne]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hU
    intro p hp
    simp [hA p hp]
  rw [deformedShiftVarianceContourVariance_eq_area_union hn u ht hf hχ hε]
  change _ = (1/(2*Real.pi^2))*(deformedShiftVarianceContourAreaPair f f χ S S K).re
  rw [hPair]

end LevyProbe
