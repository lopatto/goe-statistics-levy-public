module

public import Gaussian.DysonRankMeasurableDriver
public import Gaussian.DysonWindowBoundedRestart

/-! Translating and clipping window prefixes preserve the precise original time of observation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- Translate the first `r` units of a restart window from the original prefix ending at `r+q`. -/
def translateDysonWindowPrefix {n : ℕ} {q r : ℝ} (hq : 0 ≤ q)
    (X : DysonWindowPath n (r+q)) : DysonWindowPath n r :=
  X.comp ⟨fun t => ⟨t.val+q,add_nonneg t.property.1 hq,add_le_add_left t.property.2 q⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

theorem measurable_translateDysonWindowPrefix {n : ℕ} {q r : ℝ} (hq : 0 ≤ q) :
    Measurable (translateDysonWindowPrefix (n:=n) (r:=r) hq) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (⟨t.val+q,add_nonneg t.property.1 hq,add_le_add_left t.property.2 q⟩ :
    Icc (0:ℝ) (r+q))

theorem restrict_translateDysonWindowPath_eq_translate_prefix {n : ℕ} {q r T : ℝ}
    (hq : 0 ≤ q) (hqT : q ≤ T) (hr : r ≤ T-q) (X : DysonWindowPath n T) :
    restrictDysonWindowPath hr (translateDysonWindowPath hq hqT X) =
      translateDysonWindowPrefix hq (restrictDysonWindowPath (le_sub_iff_add_le.mp hr) X) := by
  apply ContinuousMap.ext
  intro t
  rfl

/-- A translated noise path is adapted to the shifted observation filtration. -/
theorem measurable_restartDysonWindowPath_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {q T : ℝ≥0} (hqT : q ≤ T) (X : Ω → DysonWindowPath n T)
    (hX : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)))
    (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)) :
    Measurable[ℱ (q+r)] (fun w => restrictDysonWindowPath hr
      (translateDysonWindowPath (NNReal.coe_nonneg q) (show (q:ℝ) ≤ T by exact_mod_cast hqT) (X w))) := by
  let h : (r:ℝ)+(q:ℝ) ≤ (T:ℝ) := le_sub_iff_add_le.mp hr
  have hNN : r+q ≤ T := by exact_mod_cast h
  have hFilter : ℱ (r+q) ≤ ℱ (q+r) := le_of_eq (congrArg (fun t => ℱ t) (add_comm r q))
  have hX' := (hX (r+q) hNN).mono hFilter le_rfl
  have hMeas := (measurable_translateDysonWindowPrefix (n:=n) (r:=(r:ℝ)) (NNReal.coe_nonneg q)).comp
    (show Measurable[ℱ (q+r)] (fun w => restrictDysonWindowPath h (X w)) from hX')
  have he : (fun w => restrictDysonWindowPath hr
      (translateDysonWindowPath (NNReal.coe_nonneg q) (show (q:ℝ) ≤ T by exact_mod_cast hqT) (X w))) =
      fun w => translateDysonWindowPrefix (NNReal.coe_nonneg q) (restrictDysonWindowPath h (X w)) :=
    funext fun w => restrict_translateDysonWindowPath_eq_translate_prefix _ _ _ _
  rw [he]
  exact hMeas

/-- A bounded-force replacement uses only the old force prefix at each time. -/
theorem measurable_clippedDysonWindowForce_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {T M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ T) (F : Ω → DysonWindowPath n T)
    (hF : Measurable[mΩ] (fun w => restrictDysonWindowPath hr (F w))) :
    Measurable[mΩ] (fun w => restrictDysonWindowPath hr (dysonWindowClippedForce hM (F w))) := by
  simp_rw [restrict_dysonWindowClippedForce hM hr]
  exact (continuous_dysonWindowClippedForce hM).measurable.comp hF

end LevyProbe
