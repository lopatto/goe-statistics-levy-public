module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Complex.Basic

/-! Inverting a shifted operator when a finite iterate lands in an invariant subspace. -/

@[expose] public section

noncomputable section

namespace LevyProbe

open ContinuousLinearMap

/-- If the sign-reversed `n`-th iterate lands in an invariant embedded space,
an inverse for the shifted operator on that space implies an inverse on the
entire ambient Banach space. -/
theorem isUnit_one_add_of_iterate_lands {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) (J : F →L[ℂ] E) (n : ℕ)
    (hJ : Function.Injective J) (hComm : ∀ y, T (J y) = J (S y))
    (hLand : ∀ x, ∃ y, ((-T : E →L[ℂ] E)^n) x = J y)
    (hInv : IsUnit (1 + S)) : IsUnit (1 + T) := by
  have hS : Function.Bijective (1 + S : F →L[ℂ] F) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hInv
  have hApply (x : E) : (1 + T : E →L[ℂ] E) x = x + T x := by simp
  have hInter (y : F) : (1 + T : E →L[ℂ] E) (J y) = J ((1 + S : F →L[ℂ] F) y) := by
    rw [hApply, hComm, add_apply, one_apply_eq_self, map_add]
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (1 + T : E →L[ℂ] E)).mpr
    intro x hx
    change (1 + T : E →L[ℂ] E) x = 0 at hx
    have hFix : (-T : E →L[ℂ] E) x = x := by
      rw [hApply] at hx
      rw [neg_apply]
      exact (eq_neg_of_add_eq_zero_left hx).symm
    have hIter (m : ℕ) : ((-T : E →L[ℂ] E)^m) x = x := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ', mul_apply_eq_comp, hm, hFix]
    obtain ⟨y, hy⟩ := hLand x
    rw [hIter] at hy
    have hy0 : (1 + S : F →L[ℂ] F) y = 0 := by
      apply hJ
      rw [← hInter, ← hy, hx, map_zero]
    rw [hy, show y = 0 from hS.1 (hy0.trans (map_zero _).symm), map_zero]
  · intro x
    have hDiff (m : ℕ) : ∃ y, (1 + T : E →L[ℂ] E) y = x - ((-T : E →L[ℂ] E)^m) x := by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m hm =>
        obtain ⟨y, hy⟩ := hm
        let z := ((-T : E →L[ℂ] E)^m) x
        refine ⟨y + z, ?_⟩
        rw [map_add, hy, hApply, pow_succ', mul_apply_eq_comp]
        change x - z + (z + T z) = x - (-T : E →L[ℂ] E) z
        rw [neg_apply]
        abel
    obtain ⟨y, hy⟩ := hDiff n
    obtain ⟨w, hw⟩ := hLand x
    obtain ⟨v, hv⟩ := hS.2 w
    refine ⟨y + J v, ?_⟩
    rw [map_add, hy, hInter, hv, hw, sub_add_cancel]

end LevyProbe
