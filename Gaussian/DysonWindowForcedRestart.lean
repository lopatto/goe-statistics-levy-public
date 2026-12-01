module

public import Gaussian.DysonWindowTimeTranslation
public import Gaussian.AdditiveDriftWindowForcing
public import Gaussian.AdditiveDriftWindowCompatibility
import Mathlib.Tactic.Abel

/-! Restart a forced equation using only the force on the later window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval NNReal

namespace LevyProbe

theorem translate_dysonWindowSignalPrimitive {n : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) (B : DysonWindowPath n T) (t : Icc 0 (T-q)) :
    translateDysonWindowPath hq hqT (dysonWindowSignalPrimitive (hq.trans hqT) B) t =
      dysonWindowSignalPrimitive (hq.trans hqT) B ⟨q,hq,hqT⟩ +
      dysonWindowSignalPrimitive (sub_nonneg.mpr hqT) (translateDysonWindowPath hq hqT B) t := by
  let hU := sub_nonneg.mpr hqT
  let F := extendDysonWindowPath (hq.trans hqT) B
  have hF := continuous_extendDysonWindowPath (hq.trans hqT) B
  change (∫ s in (0:ℝ)..(t.val+q), F s) = (∫ s in (0:ℝ)..q, F s) +
    ∫ s in (0:ℝ)..t.val, extendDysonWindowPath hU (translateDysonWindowPath hq hqT B) s
  have hInt : (∫ s in (0:ℝ)..t.val, extendDysonWindowPath hU (translateDysonWindowPath hq hqT B) s) =
      ∫ s in q..(t.val+q), F s := by
    calc
      _ = ∫ s in (0:ℝ)..t.val, F (s+q) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        exact extend_translateDysonWindowPath_of_mem hq hqT B ⟨hs.1,hs.2.trans t.property.2⟩
      _ = _ := by simpa only [zero_add] using intervalIntegral.integral_comp_add_right (f:=F) (a:=0) (b:=t.val) q
  rw [hInt]
  exact (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable ..) (hF.intervalIntegrable ..)).symm

/-- Only force increments on the restarted window enter the translated equation. -/
theorem AdditiveDriftWindowSolves.translate_forced {n : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R)
    {z : Fin n → ℝ} {W B X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hq.trans hqT) R z
      (W+dysonWindowSignalPrimitive (hq.trans hqT) B) X) :
    AdditiveDriftWindowSolves (sub_nonneg.mpr hqT) R (X ⟨q,hq,hqT⟩)
      (translateDysonWindowPath hq hqT W +
        dysonWindowSignalPrimitive (sub_nonneg.mpr hqT) (translateDysonWindowPath hq hqT B))
      (translateDysonWindowPath hq hqT X) := by
  let hU := sub_nonneg.mpr hqT
  intro t
  have h := (hX.translate hq hqT hR) t
  rw [translateDysonWindowPath_zero] at h
  change _ = _ + ((translateDysonWindowPath hq hqT W t +
    translateDysonWindowPath hq hqT (dysonWindowSignalPrimitive (hq.trans hqT) B) t) -
    (W ⟨q,hq,hqT⟩ + dysonWindowSignalPrimitive (hq.trans hqT) B ⟨q,hq,hqT⟩)) + _ at h
  rw [translate_dysonWindowSignalPrimitive hq hqT B t] at h
  rw [h]
  simp only [ContinuousMap.add_apply,translateDysonWindowPath_zero,dysonWindowSignalPrimitive_zero,add_zero]
  abel

/-- A forcing path can be replaced on a prefix whenever its values agree there. -/
theorem AdditiveDriftWindowSolves.restrict_eq_of_force_agrees {n : ℕ} {U T : ℝ}
    (hU : 0 ≤ U) (hUT : U ≤ T) {R : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hR : LipschitzWith K R) {z : Fin n → ℝ} {W B D X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hU.trans hUT) R z
      (W+dysonWindowSignalPrimitive (hU.trans hUT) B) X)
    (hY : AdditiveDriftWindowSolves (hU.trans hUT) R z
      (W+dysonWindowSignalPrimitive (hU.trans hUT) D) Y)
    (hForce : restrictDysonWindowPath hUT B = restrictDysonWindowPath hUT D) :
    restrictDysonWindowPath hUT X = restrictDysonWindowPath hUT Y := by
  apply hX.restrict_eq_of_drift_agrees hU hUT hR hY _ (fun _ => rfl)
  calc
    _ = restrictDysonWindowPath hUT W + dysonWindowSignalPrimitive hU (restrictDysonWindowPath hUT B) := by
      rw [← restrict_dysonWindowSignalPrimitive hU hUT B]
      rfl
    _ = _ := by
      rw [hForce,← restrict_dysonWindowSignalPrimitive hU hUT D]
      rfl

end LevyProbe
