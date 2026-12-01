module

public import Gaussian.DeformedShiftVarianceContourCentralArea
public import Gaussian.DeformedShiftT2OffRealContour

/-! The signed iterated intervals of the outer Green estimate agree
exactly with the central area used in the characteristic residual. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

theorem integral_deformedShiftVarianceContourCentralRegion_eq_paired_interval
    {q ε h : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hεh : ε ≤ h)
    {F : (ℝ × ℝ) → ℂ} (hF : ContinuousOn F (deformedShiftVarianceContourCentralRegion q ε h)) :
    (∫ p in deformedShiftVarianceContourCentralRegion q ε h, F p) =
      (∫ y in ε..h, ∫ x in (-q)..q, F (x,y))+
      (∫ y in (-h)..(-ε), ∫ x in (-q)..q, F (x,y)) := by
  let S := deformedShiftVarianceContourCentralRegion q ε h
  let D := deformedShiftVarianceContourStrip (-q) q ε h
  have hS : S = D true ∪ D false := by
    ext p
    exact (mem_deformedShiftVarianceContourStrip_union_iff hε p).symm
  have hI (s : Bool) : IntegrableOn F (D s) := by
    have hSub : D s ⊆ S := by
      rw [hS]
      cases s
      · exact subset_union_right
      · exact subset_union_left
    exact (hF.mono hSub).integrableOn_compact (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _)
  have hEq {a b : ℝ} (hab : a ≤ b) (hI : IntegrableOn F (Icc (-q) q ×ˢ Icc a b)) :
      (∫ p in Icc (-q) q ×ˢ Icc a b,F p) = ∫ y in a..b, ∫ x in (-q)..q, F (x,y) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hI
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm F hI,
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change (∫ x in Icc (-q) q,F (x,y)) = ∫ x in (-q)..q,F (x,y)
      rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith only [hq])])
  change (∫ p in S,F p) = _
  rw [hS,setIntegral_union (disjoint_deformedShiftVarianceContourStrip hε)
    (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _).measurableSet (hI true) (hI false)]
  exact congrArg₂ HAdd.hAdd (hEq hεh (hI true)) (hEq (neg_le_neg hεh) (hI false))

end LevyProbe
