module

public import Gaussian.LSYPaddedNormalizedInitialChart

/-! The actual padded chart retains both corresponding native rank charts. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- On the selected common padded rank interval, the two pure reference
charts are the exact compressed native quantiles of the same starting
matrix and stationary GOE. The GOE rank uses its original native parity. -/
def LSYPaddedNativeChartProvenance {n : ℕ} (u : UpperEntries (n+1)) (s G : ℝ)
    (center : Bool → Fin (n+1)) (lo hi : Fin (2*n+1)) (X Y : ℝ → ℝ) : Prop :=
  let N := ((n+1:ℕ):ℝ)
  let p := if Even (n+1) then (1:ℝ) else 1/2
  ∃ l h : Bool → Fin (n+1), ∃ f : Bool → ℝ → ℝ,
    (∀ b, lo = dysonPaddedRank (center b) (l b) ∧ hi = dysonPaddedRank (center b) (h b)) ∧
    X = dysonPaddedLabel (center true) (f true) ∧ Y = dysonPaddedLabel (center false) (f false) ∧
    (∀ i ∈ Icc (l true) (h true), f true i = freeClassicalLocation u s i ∧ |f true i| ≤ G/16) ∧
    (∀ i ∈ Icc (l false) (h false), |f false i| ≤ G/16 ∧ semicircleCumulativeMass (f false i) = ((i:ℝ)+p)/N)

end LevyProbe
