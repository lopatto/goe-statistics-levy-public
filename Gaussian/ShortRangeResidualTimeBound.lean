module

public import Gaussian.ShortRangeNormalizedItoEnergy
public import Gaussian.ShortRangeComparisonScales
public import Gaussian.ShortRangeResidualTailBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise optimized envelope for the normalized Itô drift. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: the core part of the normalized
residual, including the quadratic Itô correction, is bounded by the
annular error times the reciprocal smoothing and peak scales. All
exterior contributions remain as explicit additive terms. -/
theorem shortRange_normalizedResidual_le_timeEnvelope
    {scale ε mesh width radius smoothing height constant degree grad gradMass value curvatureMass
      generator drift extra valueMass force gradTail curvatureTail residualTail : ℝ}
    (hScale : 0 ≤ scale) (hε : 0 < ε) (hMesh : 0 ≤ mesh) (hWidth : mesh ≤ width)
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
    (hValueMass : valueMass ≤ constant) (hItoScale : 2 * scale ≤ constant * mesh) :
    scale * ((degree * grad * gradMass + gradTail) / (4 * ε) +
      2 * (degree * value * curvatureMass + curvatureTail)) +
      (generator + grad * (scale * drift + extra)) * valueMass + residualTail + 2 * scale * grad * gradMass ≤
    (constant^3 * ((2 * Real.sqrt (width / smoothing)) / (4 * ε) + 9 * Real.sqrt (width / smoothing)) +
      constant^2 * force) * (height / smoothing) + scale * (gradTail / (4 * ε) + 2 * curvatureTail) + residualTail := by
  let q := Real.sqrt (width/smoothing)
  let H := height/smoothing
  have hC : 0 ≤ constant := by linarith only [hConstant]
  have hH : 0 ≤ H := div_nonneg hHeight hSmooth.le
  have hC3 : constant^2 ≤ constant^3 := by
    have h := mul_le_mul_of_nonneg_right hConstant (sq_nonneg constant)
    nlinarith only [h]
  have hMicro := div_mesh_le_sqrt_width_div hWidth (hMesh.trans hWidth) hSmooth hSmall
  have hGradProd : grad * gradMass ≤ (constant * H) * (constant/smoothing) :=
    mul_le_mul hGrad hGradMass hGradMass₀ (mul_nonneg hC hH)
  have hNearG : scale * degree * grad * gradMass ≤ constant^3 * (2*q) * H := by
    calc
      _ = (scale * degree) * (grad*gradMass) := by ring
      _ ≤ (constant * radius) * ((constant * H) * (constant/smoothing)) :=
        mul_le_mul hDegree hGradProd (mul_nonneg hGrad₀ hGradMass₀) (by positivity)
      _ = (constant^3 * H) * (radius/smoothing) := by simp only [div_eq_mul_inv]; ring
      _ ≤ (constant^3 * H) * (2*q) := mul_le_mul_of_nonneg_left hRadiusUpper (by positivity)
      _ = _ := by ring
  have hNearC : scale * degree * value * curvatureMass ≤ constant^3 * (2*q) * H := by
    have hVC := mul_le_mul hValue hCurvatureMass hCurvatureMass₀ (mul_nonneg hC hHeight)
    calc
      _ = (scale * degree) * (value*curvatureMass) := by ring
      _ ≤ (constant * radius) * ((constant * height) * (constant/smoothing^2)) :=
        mul_le_mul hDegree hVC (mul_nonneg hValue₀ hCurvatureMass₀) (by positivity)
      _ = (constant^3 * H) * (radius/smoothing) := by dsimp [H]; simp only [div_eq_mul_inv, mul_inv, pow_two]; ring
      _ ≤ (constant^3 * H) * (2*q) := mul_le_mul_of_nonneg_left hRadiusUpper (by positivity)
      _ = _ := by ring
  have hFarGenerator : generator * valueMass ≤ constant^3 * (3*q) * H := by
    have hGen := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hAnnulus hH)
      (mul_le_mul_of_nonneg_right hRadiusUpper hH)) hC
    calc
      _ ≤ constant * (q*H + (2*q)*H) * constant :=
        mul_le_mul (hGenerator.trans hGen) hValueMass hValueMass₀ (by positivity)
      _ = constant^2 * ((3*q)*H) := by ring
      _ ≤ constant^3 * ((3*q)*H) := mul_le_mul_of_nonneg_right hC3 (by positivity)
      _ = _ := by ring
  have hFarDrift : grad * (scale * drift + extra) * valueMass ≤ (constant^3 * q + constant^2 * force) * H := by
    have hD : scale * drift + extra ≤ constant * q + force :=
      add_le_add (hDrift.trans (mul_le_mul_of_nonneg_left hAnnulus hC)) hExtra
    have hD₀ : 0 ≤ scale * drift + extra := by positivity
    calc
      _ ≤ (constant*H) * (constant*q + force) * constant :=
        mul_le_mul (mul_le_mul hGrad hD hD₀ (by positivity)) hValueMass hValueMass₀ (by positivity)
      _ = _ := by ring
  have hIto : 2*scale*grad*gradMass ≤ constant^3*q*H := by
    calc
      _ = (2*scale) * (grad*gradMass) := by ring
      _ ≤ (constant*mesh) * ((constant*H)*(constant/smoothing)) :=
        mul_le_mul hItoScale hGradProd (by positivity) (by positivity)
      _ = (constant^3*H) * (mesh/smoothing) := by simp only [div_eq_mul_inv]; ring
      _ ≤ (constant^3*H) * q := mul_le_mul_of_nonneg_left hMicro (by positivity)
      _ = _ := by ring
  have hNearG' := div_le_div_of_nonneg_right hNearG (by positivity : 0 ≤ 4 * ε)
  change _ ≤ (constant^3 * ((2*q)/(4*ε) + 9*q) + constant^2*force) * H +
    scale * (gradTail / (4 * ε) + 2 * curvatureTail) + residualTail
  simp only [div_eq_mul_inv] at hNearG' ⊢
  nlinarith only [hNearG', hNearC, hFarGenerator, hFarDrift, hIto]

/-- `universalityperturbation2`: the Itô correction from the continuum
profile Hessian is no larger than the optimized comparison envelope. -/
theorem shortRange_normalizedItoHessian_le_timeEnvelope
    {scale mesh width smoothing height constant value curvatureMass hessMass hessTail : ℝ}
    (hScale : 0 ≤ scale) (hMesh : 0 ≤ mesh) (hWidth : mesh ≤ width)
    (hSmooth : 0 < smoothing) (hSmall : width ≤ smoothing) (hHeight : 0 ≤ height)
    (hC : 0 ≤ constant) (hCurvatureMass₀ : 0 ≤ curvatureMass)
    (hValue : value ≤ constant * height) (hCurvatureMass : curvatureMass ≤ constant / smoothing^2)
    (hItoScale : 2*scale ≤ constant*mesh) (hHessMass : hessMass ≤ value*curvatureMass+hessTail) :
    2*scale*hessMass ≤
      constant^3 * Real.sqrt (width/smoothing) * (height/smoothing) + 2*scale*hessTail := by
  have hMicro := div_mesh_le_sqrt_width_div hWidth (hMesh.trans hWidth) hSmooth hSmall
  have hVC := mul_le_mul hValue hCurvatureMass hCurvatureMass₀ (mul_nonneg hC hHeight)
  have h := mul_le_mul_of_nonneg_left (hHessMass.trans (add_le_add hVC (le_refl hessTail)))
    (by positivity : 0 ≤ 2 * scale)
  have hMult := mul_le_mul_of_nonneg_right hItoScale
    (by positivity : 0 ≤ (constant*height)*(constant/smoothing^2))
  have hEnvelope : (constant*mesh)*((constant*height)*(constant/smoothing^2)) ≤
      constant^3 * Real.sqrt (width/smoothing) * (height/smoothing) := by
    calc
      _ = (constant^3*(height/smoothing))*(mesh/smoothing) :=
        by simp only [div_eq_mul_inv, pow_two, mul_inv]; ring
      _ ≤ (constant^3*(height/smoothing))*Real.sqrt (width/smoothing) :=
        mul_le_mul_of_nonneg_left hMicro (by positivity)
      _ = _ := by ring
  nlinarith only [h, hMult.trans hEnvelope]

end LevyProbe
