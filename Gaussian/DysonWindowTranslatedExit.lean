module

public import Gaussian.DysonWindowTimeTranslation
public import Gaussian.DysonWindowClosedExit
import Mathlib.Tactic.Linarith

/-! Translation of first-hit times after a deterministic restart before the original hit. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Before a closed hit, translating the observation window shifts the first-hit time by
exactly the elapsed time, including the terminal sentinel. -/
theorem dysonWindowFirstHit_translate {n : ℕ} {q T : ℝ} (hq : 0 ≤ q) (hqT : q ≤ T)
    {A : Set (Fin n → ℝ)} (hA : IsClosed A) (X : DysonWindowPath n T)
    (hBefore : q ≤ dysonWindowFirstHit (hq.trans hqT) A X) :
    dysonWindowFirstHit (sub_nonneg.mpr hqT) A (translateDysonWindowPath hq hqT X) =
      dysonWindowFirstHit (hq.trans hqT) A X-q := by
  let hT := hq.trans hqT
  let hU := sub_nonneg.mpr hqT
  let Y := translateDysonWindowPath hq hqT X
  let τ := dysonWindowFirstHit hT A X
  let σ := dysonWindowFirstHit hU A Y
  have hτ := dysonWindowFirstHit_mem_Icc hT hA X
  have hσ := dysonWindowFirstHit_mem_Icc hU hA Y
  change σ = τ-q
  apply le_antisymm
  · by_cases ht : τ < T
    · have hu : τ-q ∈ Icc 0 (T-q) := ⟨sub_nonneg.mpr hBefore,sub_le_sub_right hτ.2 _⟩
      have hm := dysonWindowFirstHit_state_mem_of_lt hT hA X ht
      apply dysonWindowFirstHit_le_of_state_mem hU hA Y hu
      rw [extend_translateDysonWindowPath_of_mem hq hqT X hu,sub_add_cancel]
      exact hm
    · exact hσ.2.trans (sub_le_sub_right (le_of_not_gt ht) _)
  · by_cases ht : σ < T-q
    · have he : σ+q ∈ Icc 0 T := ⟨add_nonneg hσ.1 hq,le_sub_iff_add_le.mp hσ.2⟩
      have hm := dysonWindowFirstHit_state_mem_of_lt hU hA Y ht
      change extendDysonWindowPath hU (translateDysonWindowPath hq hqT X) σ ∈ A at hm
      rw [extend_translateDysonWindowPath_of_mem hq hqT X hσ] at hm
      exact sub_le_iff_le_add.mpr (dysonWindowFirstHit_le_of_state_mem hT hA X he hm)
    · exact (sub_le_sub_right hτ.2 q).trans (le_of_not_gt ht)

end LevyProbe
