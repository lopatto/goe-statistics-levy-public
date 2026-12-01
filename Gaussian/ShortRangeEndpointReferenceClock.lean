module

public import Gaussian.TruncatedCauchyPositiveTimeVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replacing every nearby cutoff-density clock by the original homogenization time. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- The continuum profile at a nearby endpoint differs from the one
at (t₁) by its relative clock error on the (1/(N t₁)) scale. -/
theorem abs_shortRange_endpoint_density_clock_sub_le
    {N t₁ t₂ T mesh meshConstant : ℝ} (hN : 0 < N) (h₁ : 0 < t₁)
    (h₂ : 0 ≤ t₂) (h₂₁ : t₂ ≤ t₁/2) (hT : T ∈ Icc (t₁-t₂) (t₁+t₂))
    (hMesh : 0 ≤ mesh) (hMeshN : mesh ≤ meshConstant/N)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hClock : (density:ℝ)*(t₁+t₂) ≤ (cutoff:ℝ)) (ξ : ℝ) :
    let C := ((density:ℝ)/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*(density:ℝ))^2
    |mesh*truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff ξ -
      mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t₁) density cutoff ξ| ≤
      (4*meshConstant*C)*(t₂/t₁)/(N*t₁) := by
  intro C
  have hHalf : 0 < t₁/2 := half_pos h₁
  have hLow : t₁/2 ≤ T := by linarith only [h₂₁,hT.1]
  have hMax : max T t₁ ≤ t₁+t₂ := max_le hT.2 (le_add_of_nonneg_right h₂)
  have hScale : (density:ℝ)*max T t₁ ≤ (cutoff:ℝ) :=
    (mul_le_mul_of_nonneg_left hMax (by positivity)).trans hClock
  have hVar := abs_sub_truncatedCauchyLebesgueDensity_le_space_time
    hDensity hCutoff hHalf hLow (by linarith only [h₁] : t₁/2 ≤ t₁) hScale ξ ξ
  simp only [sub_self,abs_zero,mul_zero,zero_add] at hVar
  have hDiff : |T-t₁| ≤ t₂ := abs_le.mpr
    ⟨by linarith only [hT.1],by linarith only [hT.2]⟩
  have hC : 0 ≤ C := by unfold C; positivity
  have hSame :
      ((density:ℝ)/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2) /
        (Real.pi*(density:ℝ)*(t₁/2))^2 = 4*C/t₁^2 := by
    unfold C
    have hD : 0 < (density:ℝ) := hDensity
    field_simp [hD.ne',h₁.ne',Real.pi_ne_zero]
    ring
  have hVar' : |truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff ξ -
      truncatedCauchyLebesgueDensity (Real.toNNReal t₁) density cutoff ξ| ≤ (4*C/t₁^2)*t₂ := by
    rw [hSame] at hVar
    exact hVar.trans (mul_le_mul_of_nonneg_left hDiff (by positivity))
  rw [← mul_sub,abs_mul,abs_of_nonneg hMesh]
  calc
    _ ≤ mesh*((4*C/t₁^2)*t₂) := mul_le_mul_of_nonneg_left hVar' hMesh
    _ ≤ (meshConstant/N)*((4*C/t₁^2)*t₂) := mul_le_mul_of_nonneg_right hMeshN (by positivity)
    _ = _ := by field_simp [hN.ne',h₁.ne']

end LevyProbe
