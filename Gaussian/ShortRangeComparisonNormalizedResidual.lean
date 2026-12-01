module

public import Gaussian.ShortRangeComparisonActualResidual
public import Gaussian.ShortRangeResidualNorms
public import Gaussian.ShortRangeComparisonItoMasses
import Mathlib.Tactic.Ring

/-! Normalization of the actual nested-mask residual. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators NNReal

namespace LevyProbe

/-- Substituting the actual large-mask particle drift into the signed
near/far decomposition gives the normalized residual and both small
Itô terms using the same core curvature and gradient masses. -/
theorem shortRangeKernelCauchyComparisonPaths_normalized_residual_and_ito
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right small large : ℕ} (hRadius : small ≤ large)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (source : Fin n) (origin mesh : ℝ)
    (density cutoff : ℝ≥0) (s₀ s₁ t : ℝ) (ω : Ω) (core : Finset (Fin n))
    (C G A extra : Fin n → ℝ)
    {degreeMax gradMax valueMax genMax driftMax extraMax gradMass curvatureMass valueMass
      gradTail curvatureTail residualTail itoHessTail itoGradTail : ℝ}
    (hDegreeMax : 0 ≤ degreeMax) (hGradMax : 0 ≤ gradMax) (hValueMax : 0 ≤ valueMax)
    (hGenMax : 0 ≤ genMax) (hDriftMax : 0 ≤ driftMax) (hExtraMax : 0 ≤ extraMax)
    (hCurv : ∀ i, 0 ≤ C i) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let z := position t ω
    let rate := shortRangeIndexRate left right large scale z
    let degree (i : Fin n) : ℝ := (shortRangeIndexNeighbors left right small i).card
    let near := shortRangeIndexInverseGap left right small z
    let far := shortRangeIndexAnnularInverseGap left right small large z
    (∀ i, r t ω i = scale * (∑ j ∈ shortRangeIndexNeighbors left right large i, (z i-z j)⁻¹) + extra i) →
    (∀ i j, near i j ≠ 0 →
      |(p.grad t ω i-p.grad t ω j) * near i j| ≤ C i ∧
      |p.value t ω j-p.value t ω i+p.grad t ω i * (z i-z j)| ≤ C i * (z i-z j)^2) →
    (∀ i, |scale * shortRangeGenerator (fun j k => (far j k)^2) (p.value t ω) i - p.timeDeriv t ω i| ≤ G i) →
    (∀ i, |∑ j, far i j| ≤ A i) →
    (∀ i ∈ core, degree i ≤ degreeMax) → (∀ i ∈ core, |p.hess t ω i| ≤ C i) →
    (∀ i ∈ core, |p.diff t ω i| ≤ valueMax) → (∀ i ∈ core, |p.grad t ω i| ≤ gradMax) →
    (∀ i ∈ core, G i ≤ genMax) → (∀ i ∈ core, A i ≤ driftMax) → (∀ i ∈ core, |extra i| ≤ extraMax) →
    scale * (∑ i ∈ core, |p.grad t ω i|) ≤ gradMass →
    scale * (∑ i ∈ core, C i) ≤ curvatureMass →
    scale * (∑ i ∈ core, |p.diff t ω i|) ≤ valueMass →
    scale * (∑ i ∈ Finset.univ \ core, degree i * (p.grad t ω i)^2) ≤ gradTail →
    scale * (∑ i ∈ Finset.univ \ core, degree i * (|p.diff t ω i| * C i)) ≤ curvatureTail →
    scale * (∑ i ∈ Finset.univ \ core,
      |p.diff t ω i| * (G i + |p.grad t ω i| * (scale * A i + |extra i|))) ≤ residualTail →
    scale * (∑ i ∈ Finset.univ \ core, |p.diff t ω i| * |p.hess t ω i|) ≤ itoHessTail →
    scale * (∑ i ∈ Finset.univ \ core, (p.grad t ω i)^2) ≤ itoGradTail →
    (|scale * (∑ i, p.diff t ω i * (shortRangeGenerator rate (p.value t ω) i -
      p.timeDeriv t ω i - p.grad t ω i * p.particleDrift t ω i))| ≤
      (1/10 : ℝ) * (scale * shortRangeDirichletEnergy rate (p.diff t ω)) +
      (scale * ((degreeMax * gradMax * gradMass + gradTail) / (4 * (1/10 : ℝ)) +
        2 * (degreeMax * valueMax * curvatureMass + curvatureTail)) +
        (genMax + gradMax * (scale * driftMax + extraMax)) * valueMass + residualTail)) ∧
    (scale * (∑ i, |p.diff t ω i| * |p.hess t ω i|) ≤ valueMax * curvatureMass + itoHessTail ∧
      scale * (∑ i, (p.grad t ω i)^2) ≤ gradMax * gradMass + itoGradTail) := by
  intro p z rate degree near far hDrift hNear hFar hAnn hDegree hHess hV hGrad hG hA hF hGMass hCMass hVMass
    hGTail hCTail hRTail hHTail hItoGTail
  have hRaw := abs_sum_mul_shortRangeComparisonActualResidual_le hRadius z
    (p.diff t ω) (p.value t ω) (p.grad t ω) C (p.timeDeriv t ω) G A extra hScale
    (by norm_num : 0 < (1/10 : ℝ)) hCurv hNear hFar hAnn
  dsimp only at hRaw
  simp_rw [← hDrift] at hRaw
  have hNorm := abs_scaled_shortRangeResidual_le_of_local_norms core (p.diff t ω) (p.grad t ω) C degree G A extra
    hScale (by norm_num : 0 < (1/10 : ℝ)) hRaw hDegreeMax hGradMax hValueMax hGenMax hDriftMax hExtraMax
    hDegree (fun i _ => hCurv i) hV hGrad hG hA hF hGMass hCMass hVMass hGTail hCTail hRTail
  refine ⟨hNorm.trans_eq ?_,?_⟩
  · ring
  exact shortRangeComparison_ito_masses_le_of_core p t ω core C hScale hValueMax hGradMax hHess hV hGrad
    hCMass hGMass hHTail hItoGTail

end LevyProbe
