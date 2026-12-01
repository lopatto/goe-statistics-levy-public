module

public import Gaussian.ShiftHelfferPairedRectangle
public import Gaussian.DeformedShiftVarianceContourAreaUnion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The paired interval contours are the exact central product-area integral. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The positive and negative source rectangles cover the absolute
height band used in the full area. -/
theorem deformedShiftVarianceContourStrip_union_eq_abs_band
    (a b ell h : ℝ) (hEll : 0 ≤ ell) :
    deformedShiftVarianceContourStrip a b ell h true ∪ deformedShiftVarianceContourStrip a b ell h false =
      Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h} := by
  ext p
  change ((p.1 ∈ Icc a b ∧ p.2 ∈ Icc ell h) ∨ (p.1 ∈ Icc a b ∧ p.2 ∈ Icc (-h) (-ell))) ↔
    (p.1 ∈ Icc a b ∧ ell ≤ |p.2| ∧ |p.2| ≤ h)
  constructor
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · rw [abs_of_nonneg (hEll.trans hy.1)]
      exact ⟨hx,hy.1,hy.2⟩
    · have hneg : p.2 ≤ 0 := hy.2.trans (neg_nonpos.mpr hEll)
      rw [abs_of_nonpos hneg]
      exact ⟨hx,by linarith only [hy.2],by linarith only [hy.1]⟩
  · rintro ⟨hx,hl,hu⟩
    by_cases hy : 0 ≤ p.2
    · rw [abs_of_nonneg hy] at hl hu
      exact Or.inl ⟨hx,hl,hu⟩
    · rw [abs_of_neg (lt_of_not_ge hy)] at hl hu
      exact Or.inr ⟨hx,by linarith only [hu],by linarith only [hl]⟩

private theorem shiftHelfferRectangleIntegral_area
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    {S : Set ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F S)
    (hRect : ∀ p ∈ Icc a b ×ˢ Icc u v, (p.1:ℂ)+(p.2:ℂ)*Complex.I ∈ S) :
    let W (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    IntegrableOn W (Icc a b ×ˢ Icc u v) ∧
      (∫ p in Icc a b ×ˢ Icc u v, W p) = helfferDbarTwiceRectangleIntegral f χ a b u v F := by
  intro W
  let z (p : ℝ × ℝ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hz : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hC : ContinuousOn W (Icc a b ×ˢ Icc u v) :=
    (continuous_uncurry_helfferDbarTwice hf hχ).continuousOn.mul (hF.comp hz.continuousOn hRect)
  have hI : IntegrableOn W (Icc a b ×ˢ Icc u v) := hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hI,?_⟩
  change (∫ p in Icc a b ×ˢ Icc u v,W p) = ∫ y in u..v, ∫ x in a..b,W (x,y)
  rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at hI
  rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,integral_prod_symm _ hI,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le huv]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change (∫ x in Icc a b,W (x,y)) = ∫ x in a..b,W (x,y)
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab])

/-- The exact sum of both interval contours equals the central set
integral, with the original horizontal and vertical orientations. -/
theorem helfferDbarTwiceTwoSignIntegral_eq_area
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h)
    {S : Set ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F S)
    (hRect : ∀ p ∈ Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}, (p.1:ℂ)+(p.2:ℂ)*Complex.I ∈ S) :
    helfferDbarTwiceTwoSignIntegral f χ a b ell h F =
      ∫ p in Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h},
        helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
  let D := deformedShiftVarianceContourStrip a b ell h
  have hD : D true ∪ D false = Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h} :=
    deformedShiftVarianceContourStrip_union_eq_abs_band a b ell h hEll.le
  rw [← hD] at hRect ⊢
  obtain ⟨hI₁,hE₁⟩ := shiftHelfferRectangleIntegral_area hf hχ hab hEllh hF (fun p hp => hRect p (Or.inl hp))
  obtain ⟨hI₂,hE₂⟩ := shiftHelfferRectangleIntegral_area hf hχ hab (neg_le_neg hEllh) hF (fun p hp => hRect p (Or.inr hp))
  have hM : MeasurableSet (D false) := measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_union (disjoint_deformedShiftVarianceContourStrip hEll) hM hI₁ hI₂]
  exact (congrArg₂ (fun x y : ℂ => x+y) hE₁ hE₂).symm

/-- The nested signed contours agree with the deterministic area-pair
normalization, with no extra constants or changes of orientation. -/
theorem helfferDbarTwiceTwoSignIntegral_nested_eq_areaPair
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b ell h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h)
    {S : Set ℂ} (hS : IsOpen S) {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (uncurry F) (S ×ˢ {v : ℂ | v.im ≠ 0}))
    (hRect : ∀ p ∈ Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}, (p.1:ℂ)+(p.2:ℂ)*Complex.I ∈ S) :
    let D := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    let H (z : ℂ) := helfferDbarTwiceTwoSignIntegral g χ a b ell h (F z)
    helfferDbarTwiceTwoSignIntegral f χ a b ell h H = deformedShiftVarianceContourAreaPair f g χ D D F := by
  intro D H
  have hH : DifferentiableOn ℂ H S := differentiableOn_helfferDbarTwiceTwoSignIntegral_of_joint
    hS hg hχ hab hEll hEllh hF
  rw [helfferDbarTwiceTwoSignIntegral_eq_area hf hχ hab hEll hEllh hH.continuousOn hRect,
    deformedShiftVarianceContourAreaPair_eq_nested]
  have hD : MeasurableSet D := measurableSet_Icc.prod ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)).measurableSet
  apply setIntegral_congr_fun hD
  intro p hp
  let z := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let S₀ : Set ℂ := {v | v.im ≠ 0}
  have hz := hRect p hp
  have hFz : ContinuousOn (F z) S₀ := hF.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hz,hv⟩)
  have hV (q : ℝ × ℝ) (hq : q ∈ D) : (q.1:ℂ)+(q.2:ℂ)*Complex.I ∈ S₀ := by
    have h := abs_pos.mp (hEll.trans_le (show ell ≤ |q.2| from hq.2.1))
    simpa [S₀,Complex.mul_im] using h
  change helfferDbarTwice f χ p.1 p.2*H z = helfferDbarTwice f χ p.1 p.2 * _
  rw [show H z = _ from helfferDbarTwiceTwoSignIntegral_eq_area hg hχ hab hEll hEllh hFz hV]

end LevyProbe
