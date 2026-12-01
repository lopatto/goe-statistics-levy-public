module

public import Gaussian.ShortRangeComparisonExteriorDefects
public import Gaussian.ShortRangeComparisonTimeDerivativeBound
import Mathlib.Tactic.Positivity

/-! Joint polynomial bounds on the actual exterior annular defects. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The annular defects of the actual profile are bounded just from a
uniform lower annular gap and the global value and Hessian envelopes.
This yields polynomial bounds even at exterior particle labels. -/
theorem shortRangeKernelCauchyComparisonPaths_annularDefects_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right small large : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hCount : scale * (n : ℝ) ≤ 1)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t gapInv P H : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t) (ω : Ω)
    (hG₀ : 0 ≤ gapInv) (hP₀ : 0 ≤ P) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let far := shortRangeIndexAnnularInverseGap left right small large (position t ω)
    (∀ i j, |far i j| ≤ gapInv) →
    (∀ x, |p.profile.value t ω x| ≤ P) → (∀ x, |p.profile.hess t ω x| ≤ H) →
    ∀ i, |scale * shortRangeGenerator (fun j k => (far j k)^2) (p.value t ω) i - p.timeDeriv t ω i| ≤
      2 * P * gapInv^2 + 2 * (density : ℝ) * (cutoff : ℝ) * H ∧
    |∑ j, far i j| ≤ (n : ℝ) * gapInv := by
  intro p far hFar hVal hH i
  have h := shortRange_annularDefects_le_of_uniform_gap (position t ω) (p.value t ω) hScale hCount hG₀ hP₀
    (fun j => hVal (position t ω j)) hFar i
  have hTime : |p.timeDeriv t ω i| ≤ 2 * (density : ℝ) * (cutoff : ℝ) * H :=
    abs_shortRangeKernelCauchyComparisonProfile_timeDeriv_le path left right large scale amplitude source origin mesh
      hDensity hCutoff h₀ ht ω (position t ω i) (fun y _ => hH y)
  exact ⟨(abs_sub _ _).trans (add_le_add h.1 hTime),h.2⟩

end LevyProbe
