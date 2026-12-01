module

public import Gaussian.ShortRangeActualEndpointClock
public import Gaussian.TruncatedCauchyDerivativeTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive density chart bounds for the actual final cutoff profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace LevyProbe

/-- The two actual endpoint Lipschitz constants are uniformly bounded
throughout the fixed positive density chart. -/
theorem shortRange_endpoint_density_constants_le
    {density : ℝ≥0} {ρlo ρhi : ℝ} (hρlo : 0 < ρlo)
    (hLow : ρlo ≤ (density:ℝ)) (hHigh : (density:ℝ) ≤ ρhi) :
    let C := (truncatedCauchyTimeDerivativeConstant density+
      6*Real.exp (2*(density:ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density:ℝ))^2
    let Cclock := ((density:ℝ)/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*(density:ℝ))^2
    let highExp := Real.exp (2*ρhi*(Real.pi+1))
    let highClock := (ρhi/Real.pi)*(36*highExp+(8*Real.pi+2)*Real.exp (2*ρhi))
    0 ≤ C ∧ 0 ≤ Cclock ∧ C ≤ (highClock+6*highExp*Real.pi⁻¹)/(Real.pi*ρlo)^2 ∧
      Cclock ≤ (ρhi/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*ρlo)^2 := by
  intro C Cclock highExp highClock
  have hρ : 0 < (density:ℝ) := hρlo.trans_le hLow
  have hHi : 0 ≤ ρhi := hρ.le.trans hHigh
  have hDen := pow_le_pow_left₀ (show 0 ≤ Real.pi*ρlo by positivity)
    (mul_le_mul_of_nonneg_left hLow Real.pi_pos.le) 2
  have hDen₀ : 0 < (Real.pi*ρlo)^2 := by positivity
  have hExp : Real.exp (2*(density:ℝ)*(Real.pi+1)) ≤ highExp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHigh (by norm_num))
      (by positivity))
  have hExp' : Real.exp (2*(density:ℝ)) ≤ Real.exp (2*ρhi) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hHigh (by norm_num))
  have hTC : truncatedCauchyTimeDerivativeConstant density ≤ highClock := by
    unfold truncatedCauchyTimeDerivativeConstant highClock
    apply mul_le_mul (div_le_div_of_nonneg_right hHigh Real.pi_pos.le) _ (by positivity) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left hExp (by norm_num)) (mul_le_mul_of_nonneg_left hExp' (by positivity))
  refine ⟨by unfold C truncatedCauchyTimeDerivativeConstant; positivity,
    by unfold Cclock; positivity,?_,?_⟩
  · unfold C
    exact div_le_div₀ (by positivity) (add_le_add hTC (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity))) hDen₀ hDen
  · unfold Cclock
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hHigh Real.pi_pos.le) (by positivity)) hDen₀ hDen

/-- The continuum value itself has the same (1/(N t₁)) peak as the
finite kernel on the final observation window. -/
theorem abs_shortRange_endpoint_profile_le_inverse_clock
    {N time T mesh meshConstant ρlo : ℝ} (hN : 0 < N) (hTime : 0 < time) (hT : time/2 ≤ T)
    (hMesh : 0 ≤ mesh) (hMeshC : 0 ≤ meshConstant) (hMeshN : mesh ≤ meshConstant/N)
    {density cutoff : ℝ≥0} (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density:ℝ))
    (hCutoff : 0 < cutoff) (hClock : (density:ℝ)*T ≤ (cutoff:ℝ)) (x : ℝ) :
    |mesh*truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff x| ≤
      (6*meshConstant*Real.exp (2*(Real.pi+1))/(Real.pi^2*ρlo))/(N*time) := by
  have hρ : 0 < (density:ℝ) := hρlo.trans_le hDensityLo
  have hT₀ := (half_pos hTime).trans_le hT
  have hRaw := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform
    (Real.toNNReal_pos.mpr hT₀) (show 0 < density from hρ) hCutoff 0 x
  simp only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,mul_one] at hRaw
  rw [Real.coe_toNNReal _ hT₀.le] at hRaw
  let γ := Real.pi*(density:ℝ)*T
  let u := 2*T*(density:ℝ)/(cutoff:ℝ)
  have hU : u ≤ 2 := by
    unfold u
    apply (div_le_iff₀ (show 0 < (cutoff:ℝ) from hCutoff)).mpr
    nlinarith only [hClock]
  have hExp : Real.exp (u*(Real.pi+1)) ≤ Real.exp (2*(Real.pi+1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU (by positivity))
  have hγ : Real.pi*ρlo*(time/2) ≤ γ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hDensityLo Real.pi_pos.le) hT (by positivity) (by positivity)
  have hInv : γ⁻¹ ≤ (Real.pi*ρlo*(time/2))⁻¹ :=
    (inv_le_inv₀ (by unfold γ; positivity) (by positivity)).mpr hγ
  rw [abs_mul,abs_of_nonneg hMesh]
  calc
    _ ≤ mesh*(3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)) := mul_le_mul_of_nonneg_left hRaw hMesh
    _ ≤ (meshConstant/N)*(3*Real.exp (2*(Real.pi+1))*(Real.pi⁻¹*(Real.pi*ρlo*(time/2))⁻¹)) := by
      apply mul_le_mul hMeshN _ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hExp (by norm_num))
        (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp [hN.ne',hTime.ne',hρlo.ne',Real.pi_ne_zero]; ring

end LevyProbe
