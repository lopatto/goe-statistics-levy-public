module

public import Gaussian.ShortRangeComparisonSignedDrift
public import Gaussian.ShortRangeResidualNorms
public import Gaussian.ShortRangeResidualTimeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed comparison-energy error with the optimized near radius. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: after the normalized residual estimate,
the exact comparison-energy drift has the one-fifth dissipation loss
of LSY v4 (3.114). Exterior norm errors are carried explicitly. -/
theorem abs_shortRangeComparisonEnergyDrift_add_energy_le_envelope
    {Ω ι : Type*} [Fintype ι] (p : ShortRangeComparisonPaths Ω ι) (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (t : ℝ) (ω : Ω)
    {scale σ mesh width radius smoothing height constant degree grad gradMass value curvatureMass
      generator drift extra valueMass force gradTail curvatureTail residualTail hessTail itoGradTail : ℝ}
    (hScale : 0 ≤ scale) (hσ : σ^2 = 2 * scale) (hMesh : 0 ≤ mesh) (hWidth : mesh ≤ width)
    (hRadius : 0 < radius) (hSmooth : 0 < smoothing) (hSmall : width ≤ smoothing)
    (hHeight : 0 ≤ height) (hConstant : 1 ≤ constant) (hForce : 0 ≤ force)
    (hGrad₀ : 0 ≤ grad) (hGradMass₀ : 0 ≤ gradMass) (hValue₀ : 0 ≤ value)
    (hCurvatureMass₀ : 0 ≤ curvatureMass) (hDrift₀ : 0 ≤ drift)
    (hExtra₀ : 0 ≤ extra) (hValueMass₀ : 0 ≤ valueMass)
    (hAnnulus : width / radius ≤ Real.sqrt (width / smoothing))
    (hRadiusUpper : radius / smoothing ≤ 2 * Real.sqrt (width / smoothing))
    (hDegree : scale * degree ≤ constant * radius)
    (hGrad : grad ≤ constant * (height / smoothing)) (hGradMass : gradMass ≤ constant / smoothing)
    (hValue : value ≤ constant * height) (hCurvatureMass : curvatureMass ≤ constant / smoothing^2)
    (hGenerator : generator ≤ constant *
      ((width / radius) * (height / smoothing) + (radius / smoothing) * (height / smoothing)))
    (hDrift : scale * drift ≤ constant * (width / radius)) (hExtra : extra ≤ force)
    (hValueMass : valueMass ≤ constant) (hItoScale : 2 * scale ≤ constant * mesh)
    (hRate : ∀ i, p.amplitudeDrift t ω i = shortRangeGenerator rate (p.weight t ω) i)
    (hResidual : |scale * (∑ i, p.diff t ω i * (shortRangeGenerator rate (p.value t ω) i -
      p.timeDeriv t ω i - p.grad t ω i * p.particleDrift t ω i))| ≤
      (1/10 : ℝ) * (scale * shortRangeDirichletEnergy rate (p.diff t ω)) +
      (scale * ((degree * grad * gradMass + gradTail) / (4 * (1/10 : ℝ)) +
        2 * (degree * value * curvatureMass + curvatureTail)) +
        (generator + grad * (scale * drift + extra)) * valueMass + residualTail))
    (hHess : scale * (∑ i, |p.diff t ω i| * |p.hess t ω i|) ≤ value * curvatureMass + hessTail)
    (hItoGrad : scale * (∑ i, (p.grad t ω i)^2) ≤ grad * gradMass + itoGradTail) :
    |p.drift scale σ t ω + scale * shortRangeDirichletEnergy rate (p.diff t ω)| ≤
      (1/5 : ℝ) * (scale * shortRangeDirichletEnergy rate (p.diff t ω)) +
      (29 * constant^3 * Real.sqrt (width / smoothing) + 2 * constant^2 * force) * (height / smoothing) +
      2 * (scale * (gradTail / (4 * (1/10 : ℝ)) + 2 * curvatureTail) + residualTail) +
      2 * scale * (hessTail + itoGradTail) := by
  have hC : 0 ≤ constant := by linarith only [hConstant]
  have hRaw := abs_shortRangeComparisonEnergyDrift_add_energy_le p rate hSym t ω (σ := σ) hScale hRate hResidual hHess hItoGrad
  have hR := shortRange_normalizedResidual_le_timeEnvelope hScale (by norm_num : 0 < (1/10 : ℝ)) hMesh hWidth
    hRadius hSmooth hSmall hHeight hConstant hForce hGrad₀ hGradMass₀ hValue₀ hCurvatureMass₀ hDrift₀ hExtra₀
    hValueMass₀ hAnnulus hRadiusUpper hDegree hGrad hGradMass hValue hCurvatureMass hGenerator hDrift hExtra
    hValueMass hItoScale (gradTail := gradTail) (curvatureTail := curvatureTail) (residualTail := residualTail)
  have hH := shortRange_normalizedItoHessian_le_timeEnvelope hScale hMesh hWidth hSmooth hSmall hHeight
    hC hCurvatureMass₀ hValue hCurvatureMass hItoScale (le_refl (value * curvatureMass + hessTail))
  rw [hσ] at hRaw
  have hG : 0 ≤ (2 * scale) * (grad * gradMass) := by positivity
  have hR' := mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2)
  norm_num only [div_div_eq_mul_div, one_mul] at hRaw hR' ⊢
  linear_combination hRaw + hR' + hH + hG

end LevyProbe
