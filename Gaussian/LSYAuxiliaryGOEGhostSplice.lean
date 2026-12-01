module

public import Gaussian.DysonPaddedPublishedTraceTransfer

/-! The actual auxiliary paths at retained native ranks. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The actual two-GOE padded endpoint has the native splice bound at
all times and all retained ranks. This uses the same selected pair. -/
theorem eventually_measureReal_lsy_auxiliaryGOE_normalized_splice (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let P := (goe (n+1)).prod (goe (n+1))
      let Ω := UpperEntries (n+1) × UpperEntries (n+1)
      let κ := dysonPaddedEnergyScale n
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
      {center : Bool → Fin (n+1)},
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(205:ℝ)) (N^5) dysonPaddedMatrixStarts,
      (P.prod Q).real {w : Ω × DysonPaddedBrownianSamples n |
        ∃ (b : Bool) (t : Icc (0:ℝ) 1) (j : Fin (n+1)),
          N^(-100:ℝ) < |κ*R.nativePath b w t j-R.normalizedTraceTrack (fun _ => 0) w
            (dysonPaddedEndpointLabel b).val (κ*t.val) (dysonPaddedRank (center b) j)|} ≤ N^(-D) := by
  filter_upwards [eventually_measureReal_dysonPaddedPairWindow_original_bad_le 2 D] with n hSplice
  intro N P Ω κ Q _ center R
  have hLawZero : gaussianFrom (0 : UpperEntries (n+1)) 1 = goe (n+1) := by
    change (goe (n+1)).map (fun ξ : UpperEntries (n+1) => 0+Real.sqrt 1 • ξ) = goe (n+1)
    simp
  have hAt := hSplice (0 : UpperEntries (n+1)) 1 le_rfl center (Q:=Q)
  rw [hLawZero,show max ((2:ℝ)+3) 5+200=205 by norm_num] at hAt
  refine (measureReal_mono ?_).trans (hAt R (by rw [norm_zero]; positivity))
  rintro w ⟨b,t,j,hBad⟩
  refine ⟨b,t,j,?_⟩
  by_contra! h
  apply (not_lt_of_ge ?_) hBad
  rw [R.normalizedTraceTrack_at_physicalTime w (dysonPaddedEndpointLabel b) t,
    R.normalizedPath_apply_originalTime 0 (dysonPaddedEndpointLabel b) w t (dysonPaddedRank (center b) j),add_zero]
  change |κ*R.nativePath b w t j-κ*R.paddedEndpoint b w t (dysonPaddedRank (center b) j)| ≤ N^(-100:ℝ)
  rw [← mul_sub,abs_mul,abs_of_pos (dysonPaddedEnergyScale_pos n),abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (dysonPaddedEnergyScale_bounds n).2).trans h

end LevyProbe
