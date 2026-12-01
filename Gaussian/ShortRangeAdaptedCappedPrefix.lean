module

public import Gaussian.ShortRangeAdaptedCappedFamily

/-! The whole stopped observation prefix is adapted for capped forced solutions. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The earlier adapted coordinate observations determine the measurable compact prefix. -/
theorem AdditiveDriftWindowSolves.measurable_prefix_of_adapted_forcing {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0}
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L)
    (z : Ω → Fin n → ℝ) (W F X : Ω → DysonWindowPath n T)
    (hX : ∀ w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) R (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X w))
    (hz : Measurable[ℱ 0] z)
    (hW : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hF : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)))
    (r : ℝ≥0) (hr : r ≤ T) : Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)) := by
  have hEval (t : Icc (0:ℝ) (r:ℝ)) : Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w) t) := by
    let s : ℝ≥0 := t.val.toNNReal
    have hs : (s:ℝ) = t.val := Real.coe_toNNReal _ t.property.1
    have hsr : s ≤ r := NNReal.coe_le_coe.mp (hs.trans_le t.property.2)
    have h := (AdditiveDriftWindowSolves.measurable_extend_of_adapted_forcing
      hR hL z W F X hX hz hW hF s).mono (ℱ.mono hsr) le_rfl
    have he : (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (X w) s) =
        fun w => restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w) t := by
      funext w
      rw [hs,extendDysonWindowPath_of_mem _ _ ⟨t.property.1,t.property.2.trans (NNReal.coe_le_coe.mpr hr)⟩]
      rfl
    rwa [he] at h
  let _ : MeasurableSpace Ω := ℱ r
  exact ContinuousMap.measurable_iff_eval.2 hEval

end LevyProbe
