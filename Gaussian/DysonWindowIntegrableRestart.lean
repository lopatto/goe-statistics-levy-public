module

public import Gaussian.DysonWindowForcedRestart
public import Gaussian.AdditiveDriftWindowPrimitiveDerivative
import Mathlib.Tactic.Abel

/-! Later windows only require the external force to be continuous after their start. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Integrable early forcing gives an ordinary continuous force after restart. -/
def dysonWindowRestartForce {n : ℕ} {q T : ℝ} (_hqT : q ≤ T)
    {d : ℝ → Fin n → ℝ} (hc : ContinuousOn d (Icc q T)) : DysonWindowPath n (T-q) := by
  have ht (t : Icc (0:ℝ) (T-q)) : t.val+q ∈ Icc q T :=
    ⟨le_add_of_nonneg_left t.property.1,le_sub_iff_add_le.mp t.property.2⟩
  exact ⟨fun t => d (t.val+q),hc.comp_continuous
    (continuous_subtype_val.add continuous_const) ht⟩

theorem translate_dysonWindowIntegrableSignalPrimitive {n : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T)
    (hc : ContinuousOn d (Icc q T)) (t : Icc 0 (T-q)) :
    translateDysonWindowPath hq hqT (dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd) t =
      dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd ⟨q,hq,hqT⟩ +
      dysonWindowSignalPrimitive (sub_nonneg.mpr hqT) (dysonWindowRestartForce hqT hc) t := by
  let hU := sub_nonneg.mpr hqT
  let B := dysonWindowRestartForce hqT hc
  have hQ : IntervalIntegrable d volume 0 q := hd.mono_set (by
    rw [uIcc_of_le hq,uIcc_of_le (hq.trans hqT)]
    exact Icc_subset_Icc_right hqT)
  have hTq : IntervalIntegrable d volume q (t.val+q) := hd.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_left t.property.1),uIcc_of_le (hq.trans hqT)]
    exact Icc_subset_Icc hq (le_sub_iff_add_le.mp t.property.2))
  change (∫ s in (0:ℝ)..(t.val+q), d s) = (∫ s in (0:ℝ)..q, d s)+
    ∫ s in (0:ℝ)..t.val, extendDysonWindowPath hU B s
  have hInt : (∫ s in (0:ℝ)..t.val, extendDysonWindowPath hU B s) = ∫ s in q..(t.val+q), d s := by
    calc
      _ = ∫ s in (0:ℝ)..t.val, d (s+q) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        rw [extendDysonWindowPath_of_mem _ _ ⟨hs.1,hs.2.trans t.property.2⟩]
        rfl
      _ = _ := by simpa only [zero_add] using intervalIntegral.integral_comp_add_right (f:=d) (a:=0) (b:=t.val) q
  rw [hInt]
  exact (intervalIntegral.integral_add_adjacent_intervals hQ hTq).symm

/-- Restrict the original equation with integrable forcing to a later continuous-force window. -/
theorem AdditiveDriftWindowSolves.translate_integrable_forced {n : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R)
    {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T) (hc : ContinuousOn d (Icc q T))
    {z : Fin n → ℝ} {W X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hq.trans hqT) R z
      (W+dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd) X) :
    AdditiveDriftWindowSolves (sub_nonneg.mpr hqT) R (X ⟨q,hq,hqT⟩)
      (translateDysonWindowPath hq hqT W +
        dysonWindowSignalPrimitive (sub_nonneg.mpr hqT) (dysonWindowRestartForce hqT hc))
      (translateDysonWindowPath hq hqT X) := by
  intro t
  have h := (hX.translate hq hqT hR) t
  rw [translateDysonWindowPath_zero] at h
  change _ = _ + ((translateDysonWindowPath hq hqT W t +
    translateDysonWindowPath hq hqT (dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd) t) -
    (W ⟨q,hq,hqT⟩ + dysonWindowIntegrableSignalPrimitive (hq.trans hqT) hd ⟨q,hq,hqT⟩)) + _ at h
  rw [translate_dysonWindowIntegrableSignalPrimitive hq hqT hd hc t] at h
  rw [h]
  simp only [ContinuousMap.add_apply,translateDysonWindowPath_zero,dysonWindowSignalPrimitive_zero,add_zero]
  abel

end LevyProbe
