module

public import Gaussian.ShiftHelfferStableAreaLinearity
import Mathlib.Tactic.Ring

/-! The retained area pairing respects the pointwise separation of three errors. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff

namespace LevyProbe

/-- The pointwise decomposition of a jointly continuous kernel on the retained
domains yields the exact signed difference of pairings after subtracting a reference. -/
theorem deformedShiftVarianceContourAreaPair_sub_eq_three_of_mapsTo
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {D D' : Set (ℝ×ℝ)} (hD : IsCompact D) (hD' : IsCompact D')
    {U V : Set ℂ}
    (hU : MapsTo (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) D U)
    (hV : MapsTo (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) D' V)
    {K P Q E R : ℂ → ℂ → ℂ}
    (hP : ContinuousOn (uncurry P) (U ×ˢ V)) (hQ : ContinuousOn (uncurry Q) (U ×ˢ V))
    (hE : ContinuousOn (uncurry E) (U ×ˢ V)) (hR : ContinuousOn (uncurry R) (U ×ˢ V))
    (hPoint : ∀ z ∈ U, ∀ w ∈ V, K z w = P z w+Q z w+E z w) :
    deformedShiftVarianceContourAreaPair f g χ D D' K -
        deformedShiftVarianceContourAreaPair f g χ D D' R =
      deformedShiftVarianceContourAreaPair f g χ D D' P +
        deformedShiftVarianceContourAreaPair f g χ D D' Q +
        deformedShiftVarianceContourAreaPair f g χ D D' (fun z w => E z w-R z w) := by
  let area := deformedShiftVarianceContourAreaPair f g χ D D'
  let S (z w : ℂ) := P z w+Q z w
  have hS : ContinuousOn (uncurry S) (U ×ˢ V) := hP.add hQ
  have hSum : area S = area P+area Q := by
    simpa only [area,S,one_mul] using
      deformedShiftVarianceContourAreaPair_add_scaled_of_mapsTo hf hg hχ hD hD' hU hV hP hQ 1
  have hRest : area (fun z w => E z w-R z w) = area E-area R := by
    simpa only [area,neg_one_mul,sub_eq_add_neg] using
      deformedShiftVarianceContourAreaPair_add_scaled_of_mapsTo hf hg hχ hD hD' hU hV hE hR (-1)
  have hSplit : area K = area (fun z w => S z w+E z w) := by
    unfold area deformedShiftVarianceContourAreaPair
    apply setIntegral_congr_fun hD.measurableSet
    intro p hp
    apply setIntegral_congr_fun hD'.measurableSet
    intro q hq
    exact congrArg (fun k : ℂ => helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*k)
      (hPoint _ (hU hp) _ (hV hq))
  have hTotal : area (fun z w => S z w+E z w) = area S+area E := by
    simpa only [area,one_mul] using
      deformedShiftVarianceContourAreaPair_add_scaled_of_mapsTo hf hg hχ hD hD' hU hV hS hE 1
  change area K-area R = area P+area Q+area (fun z w => E z w-R z w)
  rw [hSplit,hTotal,hSum,hRest]
  ring

end LevyProbe
