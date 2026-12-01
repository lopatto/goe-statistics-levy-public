module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized last-step error on the common LSY endpoint window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- Convert the last-step Cauchy–Schwarz error, the flat-grid variation
and the omitted row mass to the common scale (1/(N t₁)). -/
theorem shortRange_endpoint_error_le_from_average
    {N t₁ t₂ T radius mesh peakMass profileLipschitz tail avgSq power farValue
      avgConstant meshConstant farConstant : ℝ}
    (hN : 0 < N) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₂₁ : t₂ ≤ t₁)
    (hT : t₁/2 ≤ T-2*t₂) (hr : 0 < radius)
    (hMesh : 0 ≤ mesh) (hMass : 0 ≤ peakMass) (hLipschitz : 0 ≤ profileLipschitz)
    (hTail : 0 ≤ tail) (hPower : 0 ≤ power) (hAvgC : 0 ≤ avgConstant)
    (hMeshC : 0 ≤ meshConstant) (hFarC : 0 ≤ farConstant)
    (hMeshN : mesh ≤ meshConstant/N) (hFarValue : farValue ≤ farConstant/(N*t₁))
    (hAvg : avgSq ≤ avgConstant*power/(N*t₁)^2)
    (hRadius : radius ≤ 2*(N*t₁)*Real.sqrt (t₂/t₁))
    (hRadiusTail : (N*t₂)/radius ≤ Real.sqrt (t₂/t₁)) :
    peakMass*Real.sqrt (((2*t₁-t₁/2)/t₂)*avgSq) +
      mesh*profileLipschitz*(2*t₂+mesh*radius)/(T-2*t₂)^2 +
      ((2*tail)*(N*t₂)*(2/radius))*farValue ≤
      ((peakMass*Real.sqrt (2*avgConstant))*Real.sqrt (power/(t₂/t₁)) +
        (8*meshConstant*profileLipschitz*(1+meshConstant)+4*tail*farConstant)*Real.sqrt (t₂/t₁))/(N*t₁) := by
  let W := N*t₁
  let A := t₂/t₁
  let S := Real.sqrt A
  let F := T-2*t₂
  have hW : 0 < W := mul_pos hN h₁
  have hA : 0 < A := div_pos h₂ h₁
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hA₁ : A ≤ 1 := (div_le_one h₁).mpr h₂₁
  have hS₁ : S ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA₁
  have hAS : A ≤ S := by
    have q := mul_le_mul_of_nonneg_left hS₁ hS
    rw [mul_one,← pow_two,Real.sq_sqrt hA.le] at q
    exact q
  have ht₂ : t₂ ≤ t₁*S := by
    have q := mul_le_mul_of_nonneg_left hAS h₁.le
    have hEq : t₁*A = t₂ := by unfold A; field_simp [h₁.ne']
    rwa [hEq] at q
  have hF₀ : 0 < F := (half_pos h₁).trans_le hT
  have hSumBound : ((2*t₁-t₁/2)/t₂)*avgSq ≤
      (2*avgConstant)*(power/A)/W^2 := by
    have hRatio : 0 ≤ (2*t₁-t₁/2)/t₂ := by
      apply div_nonneg _ h₂.le
      linarith only [h₁]
    calc
      _ ≤ ((2*t₁-t₁/2)/t₂)*(avgConstant*power/W^2) :=
        mul_le_mul_of_nonneg_left hAvg hRatio
      _ ≤ ((2*t₁)/t₂)*(avgConstant*power/W^2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by linarith only [h₁] : 2*t₁-t₁/2 ≤ 2*t₁) h₂.le) (by positivity)
      _ = _ := by unfold A; field_simp [h₁.ne',h₂.ne',hW.ne']
  have hSqrt : peakMass*Real.sqrt (((2*t₁-t₁/2)/t₂)*avgSq) ≤
      ((peakMass*Real.sqrt (2*avgConstant))*Real.sqrt (power/A))/W := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSumBound) hMass).trans_eq ?_
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ 2*avgConstant),Real.sqrt_sq hW.le]
    ring
  have hGrid : mesh*radius ≤ 2*meshConstant*t₁*S := by
    calc
      _ ≤ (meshConstant/N)*radius := mul_le_mul_of_nonneg_right hMeshN hr.le
      _ ≤ (meshConstant/N)*(2*W*S) := mul_le_mul_of_nonneg_left hRadius (by positivity)
      _ = _ := by unfold W; field_simp [hN.ne']
  have hDisplacement : 2*t₂+mesh*radius ≤ 2*t₁*(1+meshConstant)*S := by
    have q := mul_le_mul_of_nonneg_left ht₂ (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [q,hGrid]
  have hDerivative : mesh*profileLipschitz*(2*t₂+mesh*radius)/F^2 ≤
      (8*meshConstant*profileLipschitz*(1+meshConstant))*S/W := by
    have hNumer : 0 ≤ (meshConstant/N)*profileLipschitz*(2*t₁*(1+meshConstant)*S) := by positivity
    calc
      _ ≤ ((meshConstant/N)*profileLipschitz*(2*t₁*(1+meshConstant)*S))/F^2 :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hMeshN hLipschitz)
          hDisplacement (by positivity) (by positivity)) (sq_nonneg _)
      _ ≤ ((meshConstant/N)*profileLipschitz*(2*t₁*(1+meshConstant)*S))/(t₁/2)^2 :=
        div_le_div_of_nonneg_left hNumer (sq_pos_of_pos (half_pos h₁)) ((sq_le_sq₀ (half_pos h₁).le hF₀.le).mpr hT)
      _ = _ := by unfold W; field_simp [hN.ne',h₁.ne']; ring
  have hFar : ((2*tail)*(N*t₂)*(2/radius))*farValue ≤ (4*tail*farConstant)*S/W := by
    calc
      _ ≤ ((2*tail)*(N*t₂)*(2/radius))*(farConstant/W) :=
        mul_le_mul_of_nonneg_left hFarValue (by positivity)
      _ = ((4*tail)*(farConstant/W))*((N*t₂)/radius) := by ring
      _ ≤ ((4*tail)*(farConstant/W))*S := mul_le_mul_of_nonneg_left hRadiusTail (by positivity)
      _ = _ := by ring
  have h := add_le_add (add_le_add hSqrt hDerivative) hFar
  refine h.trans_eq ?_
  dsimp only [W,A,S]
  simp only [div_eq_mul_inv]
  ring

end LevyProbe
