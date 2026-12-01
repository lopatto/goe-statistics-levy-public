module

public import Gaussian.ShortRangeShiftedPrimitiveVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recovering the ordinary forced equation on every positive-time subwindow. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

/-- The derivative of the integrated forcing is available on a positive subinterval
even when the forcing has no continuous value at the initial time. -/
theorem hasDerivWithinAt_dysonWindowIntegrableSignalPrimitive
    {n : ℕ} {T a b t : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : b ≤ T) (ht : t ∈ Icc a b)
    {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T)
    (hdMeas : AEStronglyMeasurable d volume) (hCont : ContinuousOn d (Icc a b)) :
    HasDerivWithinAt (extendDysonWindowPath hT (dysonWindowIntegrableSignalPrimitive hT hd))
      (d t) (Icc a b) t := by
  let _ : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hSub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have ht' := hSub ht
  have hi : IntervalIntegrable d volume 0 t := hd.mono_set (by
    rw [uIcc_of_le ht'.1,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht'.2)
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc a b) (t:=Icc a b) hi
    hdMeas.stronglyMeasurableAtFilter (hCont t ht)
  apply h.congr_of_mem _ ht
  intro u hu
  rw [extendDysonWindowPath_of_mem hT _ (hSub hu)]
  rfl

/-- The shifted comparison and the integrable forcing primitive give the original
shortened variation equation on each positive-time closed subinterval. -/
theorem ShortRangeForcedSolutionOn.of_shifted_integrable_primitive
    {n : ℕ} {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : b ≤ T)
    {R : ℝ → Fin n → Fin n → ℝ} {D : DysonWindowPath n T}
    {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T)
    (hdMeas : AEStronglyMeasurable d volume) (hCont : ContinuousOn d (Icc a b))
    (h : let Φ := dysonWindowIntegrableSignalPrimitive hT hd
      ShortRangeForcedSolutionOn R
        (fun t => shortRangeGenerator (R t) (extendDysonWindowPath hT Φ t))
        (extendDysonWindowPath hT (D-Φ)) (Icc 0 T)) :
    ShortRangeForcedSolutionOn R d (extendDysonWindowPath hT D) (Icc a b) := by
  let Φ := dysonWindowIntegrableSignalPrimitive hT hd
  let φ := extendDysonWindowPath hT Φ
  let x := extendDysonWindowPath hT D
  have hSub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  intro t ht
  have hRaw := (h t (hSub ht)).mono hSub
  change HasDerivWithinAt (fun u => x u-φ u)
    (shortRangeGenerator (R t) (x t-φ t)+shortRangeGenerator (R t) (φ t)) (Icc a b) t at hRaw
  have hp := hasDerivWithinAt_dysonWindowIntegrableSignalPrimitive hT ha hb ht hd hdMeas hCont
  have hh := hRaw.add hp
  have he : (fun u => x u-φ u)+(φ : ℝ → Fin n → ℝ) = x := by
    funext u
    exact sub_add_cancel (x u) (φ u)
  change HasDerivWithinAt ((fun u => x u-φ u)+φ)
    ((shortRangeGenerator (R t) (x t-φ t)+shortRangeGenerator (R t) (φ t))+d t) (Icc a b) t at hh
  rw [he,shortRangeGenerator_sub,sub_add_cancel] at hh
  exact hh

end LevyProbe
