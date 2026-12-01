module

public import Gaussian.ShortRangeExponentialWeight
public import Gaussian.ShortRangeWeightBounds
public import Gaussian.ShortRangeSmoothCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The initial and distant cutoff weights on both sides of the anchor. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The same smooth spatial cutoff controls an interior source near zero,
an exterior source on the less weighted side, and a distant target. -/
theorem shortRange_cutoff_anchor_bounds {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hψ : Differentiable ℝ ψ) (hOdd : ∀ x, ψ (-x) = -ψ x)
    (hId : ∀ x, |x| ≤ a → ψ x = -x) (hD : ∀ x, -deriv ψ x ∈ Icc (0:ℝ) 1) :
    (∀ x, |ψ x| ≤ |x|) ∧ (∀ x ≥ 0, ψ x ≤ 0) ∧
      (∀ {d x : ℝ}, 0 ≤ d → x ≤ -d → min d a ≤ ψ x) ∧
      (∀ {d x : ℝ}, 0 ≤ d → d ≤ x → min d a ≤ -ψ x) := by
  have h0 : ψ 0 = 0 := by simpa using hId 0 (by simpa using ha)
  have hAnti : Antitone ψ := antitone_of_deriv_nonpos hψ fun x => neg_nonneg.mp (hD x).1
  have hDeriv (x : ℝ) : |deriv ψ x| ≤ 1 := by
    rw [abs_of_nonpos (neg_nonneg.mp (hD x).1)]
    exact (hD x).2
  have hFar {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ -d) : min d a ≤ ψ x := by
    have hB : |-min d a| ≤ a := by
      rw [abs_neg,abs_of_nonneg (le_min hd ha)]
      exact min_le_right _ _
    calc
      min d a = ψ (-min d a) := by rw [hId _ hB,neg_neg]
      _ ≤ ψ x := hAnti (hx.trans (neg_le_neg (min_le_left _ _)))
  refine ⟨?_,fun x hx => h0 ▸ hAnti hx,hFar,?_⟩
  · intro x
    simpa only [h0,sub_zero,one_mul] using abs_shortRange_weight_sub_le hψ hDeriv x 0
  · intro d x hd hx
    rw [← hOdd]
    exact hFar hd (neg_le_neg hx)

end LevyProbe
