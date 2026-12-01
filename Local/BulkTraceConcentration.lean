module

public import Local.TraceConcentration
public import EntryLaw.CoupledPairs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The trace concentration scale at the bottom and top of the bulk corridor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `localz1z0`: half of the target accuracy eventually dominates the
trace concentration threshold uniformly above the lower height. -/
theorem eventually_bulk_traceDeviation_le {ϖ κ : ℝ} (hκ : κ < 1/2-ϖ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      4*Real.log n/(Real.sqrt n*η) ≤ (1/2)*(n : ℝ)^(-κ) := by
  let d := 1/2-ϖ-κ
  have hd : 0 < d := sub_pos.mpr hκ
  have hSmall := (isLittleO_log_rpow_atTop hd).bound (by norm_num : (0 : ℝ) < 1/8)
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNat.eventually hSmall,hNat.eventually_ge_atTop (1 : ℝ)] with n hSmall hN
  intro η hη hFloor
  have hn : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have hLog : 0 ≤ Real.log n := Real.log_nonneg hN
  have hRate : Real.log n ≤ 1/8*(n : ℝ)^d := by
    change ‖Real.log (n : ℝ)‖ ≤ (1/8)*‖(n : ℝ)^d‖ at hSmall
    simpa only [Real.norm_of_nonneg hLog,Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] using hSmall
  have hInv : η⁻¹ ≤ (n : ℝ)^ϖ := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hn (-ϖ)) hFloor
    rwa [Real.rpow_neg hn.le,inv_inv] at h
  have hPow : ((n : ℝ)^(1/2 : ℝ))⁻¹*(n : ℝ)^ϖ = (n : ℝ)^(ϖ-1/2) := by
    rw [← Real.rpow_neg hn.le,← Real.rpow_add hn]
    congr 1
    ring
  calc
    _ = 4*Real.log n*(((n : ℝ)^(1/2 : ℝ))⁻¹*η⁻¹) := by
      rw [Real.sqrt_eq_rpow,div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ 4*Real.log n*(((n : ℝ)^(1/2 : ℝ))⁻¹*(n : ℝ)^ϖ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
    _ = 4*Real.log n*(n : ℝ)^(ϖ-1/2) := by rw [hPow]
    _ ≤ 4*(1/8*(n : ℝ)^d)*(n : ℝ)^(ϖ-1/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRate (by norm_num)) (by positivity)
    _ = (1/2)*(n : ℝ)^(-κ) := by
      have he : d+(ϖ-1/2) = -κ := by unfold d; ring
      rw [← he,Real.rpow_add hn]
      ring

/-- `mnexpectationnearmnimaginary`: the actual removal law has the exact
logarithmic trace concentration of its upper-triangular product. -/
theorem measureReal_removedLawAtCutoff_traceDeviation_le {α : ℝ}
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (E η : ℝ) (hη : 0 < η) :
    let μ := removedLawAtCutoff p law n
    let t := 4*Real.log n/(Real.sqrt n*η)
    μ.real {x | t < ‖traceResolvent x E η - ∫ y, traceResolvent y E η ∂μ‖} ≤
      4*Real.exp (-(Real.log n)^2) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let a := law.joint.map (removalEntryValue p n)
  let _ : IsProbabilityMeasure a :=
    (Measure.isProbabilityMeasure_map_iff (measurable_removalEntryValue p n).aemeasurable).2 inferInstance
  have hEq : removedLawAtCutoff p law n = Measure.pi (fun _ : UpperIndex n => a) := by
    rw [removedLawAtCutoff_eq_pi_map]
    simp only [a,map_removalEntryValue p law n]
  simp only [hEq]
  exact (traceResolvent_log_concentration hn (fun _ => a) E η hη).1

theorem measureReal_removedLaw_traceDeviation_le {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (E η : ℝ) (hη : 0 < η) :
    let μ := removedLaw p law n
    let t := 4*Real.log n/(Real.sqrt n*η)
    μ.real {x | t < ‖traceResolvent x E η - ∫ y, traceResolvent y E η ∂μ‖} ≤
      4*Real.exp (-(Real.log n)^2) := by
  simpa only [removedLawAtCutoff_project] using
    measureReal_removedLawAtCutoff_traceDeviation_le p.toRemovalCutoff law hn E η hη

end LevyProbe
