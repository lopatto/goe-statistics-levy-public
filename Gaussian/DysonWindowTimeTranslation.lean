module

public import Gaussian.ShortRangeCappedPrefixEquation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Restricting a compact drift equation to a later initial time. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Identify a window of length `T-q` with the final subinterval of the original window. -/
def dysonWindowTimeTranslation {q T : ℝ} (hq : 0 ≤ q) (_hqT : q ≤ T) :
    C(Icc (0:ℝ) (T-q), Icc (0:ℝ) T) :=
  ⟨fun t => ⟨t.val+q, add_nonneg t.property.1 hq, (le_sub_iff_add_le.mp t.property.2)⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

/-- Translate the final subinterval to a window beginning at zero. -/
def translateDysonWindowPath {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    (X : DysonWindowPath n T) : DysonWindowPath n (T-q) :=
  X.comp (dysonWindowTimeTranslation hq hqT)

theorem continuous_translateDysonWindowPath {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T) :
    Continuous (translateDysonWindowPath (n:=n) hq hqT) :=
  (dysonWindowTimeTranslation hq hqT).continuous_precomp

theorem translateDysonWindowPath_zero {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    (X : DysonWindowPath n T) :
    translateDysonWindowPath hq hqT X ⟨0,left_mem_Icc.2 (sub_nonneg.mpr hqT)⟩ = X ⟨q,hq,hqT⟩ := by
  change X ⟨0+q,_⟩ = X ⟨q,_⟩
  congr 1
  exact Subtype.ext (zero_add q)

theorem extend_translateDysonWindowPath_of_mem {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    (X : DysonWindowPath n T) {u : ℝ} (hu : u ∈ Icc 0 (T-q)) :
    extendDysonWindowPath (sub_nonneg.mpr hqT) (translateDysonWindowPath hq hqT X) u =
      extendDysonWindowPath (hq.trans hqT) X (u+q) := by
  rw [extendDysonWindowPath_of_mem _ _ hu,
    extendDysonWindowPath_of_mem _ _ ⟨add_nonneg hu.1 hq,le_sub_iff_add_le.mp hu.2⟩]
  rfl

/-- Restarting a continuous additive-signal equation at `q` preserves its drift. -/
theorem AdditiveDriftWindowSolves.translate {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R)
    {z : Fin n → ℝ} {W X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hq.trans hqT) R z W X) :
    AdditiveDriftWindowSolves (sub_nonneg.mpr hqT) R (X ⟨q,hq,hqT⟩)
      (translateDysonWindowPath hq hqT W) (translateDysonWindowPath hq hqT X) := by
  intro t
  let hU := sub_nonneg.mpr hqT
  have ht : t.val + q ∈ Icc 0 T := ⟨add_nonneg t.property.1 hq,le_sub_iff_add_le.mp t.property.2⟩
  let F (s : ℝ) := R (extendDysonWindowPath (hq.trans hqT) X s)
  have hF : Continuous F := hR.comp (continuous_extendDysonWindowPath (hq.trans hqT) X)
  have hAdj : (∫ s in (0:ℝ)..q, F s)+(∫ s in q..(t.val+q), F s) =
      ∫ s in (0:ℝ)..(t.val+q), F s :=
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable ..) (hF.intervalIntegrable ..)
  have hInt : (∫ s in (0:ℝ)..t.val,
      R (extendDysonWindowPath hU (translateDysonWindowPath hq hqT X) s)) =
      ∫ s in q..(t.val+q), F s := by
    calc
      _ = ∫ s in (0:ℝ)..t.val, F (s+q) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        change R (extendDysonWindowPath hU (translateDysonWindowPath hq hqT X) s) = _
        rw [extend_translateDysonWindowPath_of_mem hq hqT X ⟨hs.1,hs.2.trans t.property.2⟩]
      _ = _ := by simpa only [zero_add] using intervalIntegral.integral_comp_add_right (f:=F) (a:=0) (b:=t.val) q
  rw [translateDysonWindowPath_zero,hInt]
  change X ⟨t.val+q,ht⟩ = X ⟨q,hq,hqT⟩ + (W ⟨t.val+q,ht⟩-W ⟨q,hq,hqT⟩) + _
  rw [hX ⟨t.val+q,ht⟩, hX ⟨q,hq,hqT⟩]
  change _ + _ + (∫ s in (0:ℝ)..(t.val+q), F s) = _ + _ + (∫ s in q..(t.val+q), F s)
  rw [← hAdj]
  abel

end LevyProbe
