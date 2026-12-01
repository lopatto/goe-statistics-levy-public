module

public import Gaussian.ShortRangeCutoffWeights

/-! Both orientations of the same smooth finite-speed weight. -/

@[expose] public section

open Set
open scoped ContDiff

namespace LevyProbe

/-- The smooth cutoff can weight either crossing direction. Its plateaus,
initial bounds, distant lower bound and curvature all use the same width. -/
theorem exists_shortRange_directedCutoff :
    ∃ C ≥ (0:ℝ), ∀ {halfWidth ramp : ℝ}, 0 ≤ halfWidth → 0 < ramp → ∀ reverse : Bool,
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
        (∀ x ≤ -(halfWidth+ramp), ψ x = if reverse then -(halfWidth+ramp/2) else halfWidth+ramp/2) ∧
        (∀ x ≥ halfWidth+ramp, ψ x = if reverse then halfWidth+ramp/2 else -(halfWidth+ramp/2)) ∧
        (∀ x, |deriv ψ x| ≤ 1) ∧ (∀ x, |deriv (deriv ψ) x| ≤ C/ramp) ∧
        (∀ x, |ψ x| ≤ |x|) ∧
        (∀ x, (if reverse then x ≤ 0 else 0 ≤ x) → ψ x ≤ 0) ∧
        ∀ {d x : ℝ}, 0 ≤ d → (if reverse then d ≤ x else x ≤ -d) → min d halfWidth ≤ ψ x := by
  obtain ⟨C,hC,hCut⟩ := exists_shortRange_smoothCutoff
  refine ⟨C,hC,fun {a d} ha hd reverse => ?_⟩
  obtain ⟨f,hf,hOdd,hId,hRight,hD,hDD⟩ := hCut ha hd
  have hDiff : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨hAbs,hSide,hLeft,hFarRight⟩ := shortRange_cutoff_anchor_bounds ha hDiff hOdd hId hD
  have hPlateL (x : ℝ) (hx : x ≤ -(a+d)) : f x = a+d/2 := by
    have h := hRight (-x) (by linarith only [hx])
    rw [hOdd] at h
    linarith only [h]
  have hDeriv (x : ℝ) : |deriv f x| ≤ 1 := by
    rw [abs_of_nonpos (neg_nonneg.mp (hD x).1)]
    exact (hD x).2
  cases reverse
  · exact ⟨f,hf,hPlateL,hRight,hDeriv,hDD,hAbs,hSide,hLeft⟩
  · have hDerivNeg : deriv (-f) = -deriv f := by
      funext x
      exact (hDiff x).hasDerivAt.neg.deriv
    have hDDiff : Differentiable ℝ (deriv f) :=
      (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
    have hD2Neg : deriv (deriv (-f)) = -deriv (deriv f) := by
      rw [hDerivNeg]
      funext x
      exact (hDDiff x).hasDerivAt.neg.deriv
    refine ⟨-f,hf.neg,?_,?_,?_,?_,?_,?_,hFarRight⟩
    · intro x hx
      change -f x = -(a+d/2)
      rw [hPlateL x hx]
    · intro x hx
      change -f x = a+d/2
      rw [hRight x hx,neg_neg]
    · intro x
      rw [hDerivNeg,Pi.neg_apply,abs_neg]
      exact hDeriv x
    · intro x
      rw [hD2Neg,Pi.neg_apply,abs_neg]
      exact hDD x
    · intro x
      simpa only [Pi.neg_apply,abs_neg] using hAbs x
    · intro x hx
      have h := hLeft (d:=0) le_rfl (by simpa using hx)
      rw [min_eq_left ha] at h
      exact neg_nonpos.mpr h

end LevyProbe
