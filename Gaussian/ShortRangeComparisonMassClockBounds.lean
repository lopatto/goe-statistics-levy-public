module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform physical age bounds for the expected finite comparison masses. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The broad positive density chart controls all dimensionless
ratios used in the normalized block-mass comparison. -/
theorem shortRangeComparison_mass_clock_bounds
    {N time age mesh rigidity ρ ρlo ρhi cutoff rigidConstant growth : ℝ}
    (hN : 0 < N) (hTime : 0 < time) (hAgeLower : time/4 ≤ age) (hAgeUpper : age ≤ 2*time)
    (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ ρ) (hDensityHi : ρ ≤ ρhi)
    (hCutoff : 0 < cutoff) (hClock : ρ*age ≤ cutoff)
    (hRigid : 0 ≤ rigidity) (hMesh : mesh = (N*ρ)⁻¹) (hRigidSize : rigidity ≤ rigidConstant*growth/N) :
    let γ := Real.pi*ρ*age
    let u := 2*age*ρ/cutoff
    let x := N*time
    0 < γ ∧
      mesh/γ ≤ (4/(Real.pi*ρlo^2))/x ∧
      rigidity/γ ≤ (4*rigidConstant/(Real.pi*ρlo))*growth/x ∧
      (ρ*age)/mesh ≤ (2*ρhi^2)*x ∧
      Real.exp u ≤ Real.exp 2 ∧ Real.exp (u*(Real.pi+1)) ≤ Real.exp (2*(Real.pi+1)) := by
  intro γ u x
  have hρ := hρlo.trans_le hDensityLo
  have hAge := (div_pos hTime (by norm_num : (0:ℝ) < 4)).trans_le hAgeLower
  have hX : 0 < x := mul_pos hN hTime
  have hγ : 0 < γ := by unfold γ; positivity
  have hγLower : Real.pi*ρlo*(time/4) ≤ γ := by
    unfold γ
    exact mul_le_mul (mul_le_mul_of_nonneg_left hDensityLo Real.pi_pos.le) hAgeLower
      (by positivity) (by positivity)
  have hγBase : 0 < Real.pi*ρlo*(time/4) := by positivity
  have hMeshUpper : mesh ≤ (N*ρlo)⁻¹ := by
    rw [hMesh]
    exact (inv_le_inv₀ (mul_pos hN hρ) (mul_pos hN hρlo)).mpr (mul_le_mul_of_nonneg_left hDensityLo hN.le)
  have hRigC : 0 ≤ rigidConstant*growth/N := hRigid.trans hRigidSize
  have hMeshBound : mesh/γ ≤ (4/(Real.pi*ρlo^2))/x := by
    calc
      _ ≤ (N*ρlo)⁻¹/γ := div_le_div_of_nonneg_right hMeshUpper hγ.le
      _ ≤ (N*ρlo)⁻¹/(Real.pi*ρlo*(time/4)) :=
        div_le_div_of_nonneg_left (by positivity) hγBase hγLower
      _ = _ := by unfold x; field_simp [hN.ne',hTime.ne',hρlo.ne',Real.pi_ne_zero]
  have hRigidBound : rigidity/γ ≤ (4*rigidConstant/(Real.pi*ρlo))*growth/x := by
    calc
      _ ≤ (rigidConstant*growth/N)/γ := div_le_div_of_nonneg_right hRigidSize hγ.le
      _ ≤ (rigidConstant*growth/N)/(Real.pi*ρlo*(time/4)) :=
        div_le_div_of_nonneg_left hRigC hγBase hγLower
      _ = _ := by unfold x; field_simp [hN.ne',hTime.ne',hρlo.ne',Real.pi_ne_zero]
  have hDensitySq : ρ^2 ≤ ρhi^2 := pow_le_pow_left₀ hρ.le hDensityHi 2
  have hTail : ρ*age/mesh ≤ (2*ρhi^2)*x := by
    rw [hMesh,div_inv_eq_mul]
    calc
      _ = (N*ρ^2)*age := by ring
      _ ≤ (N*ρhi^2)*(2*time) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDensitySq hN.le) hAgeUpper hAge.le (by positivity)
      _ = _ := by unfold x; ring
  have hU : u ≤ 2 := by
    unfold u
    apply (div_le_iff₀ hCutoff).mpr
    nlinarith only [hClock]
  exact ⟨hγ,hMeshBound,hRigidBound,hTail,Real.exp_le_exp.mpr hU,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU (by positivity))⟩

end LevyProbe
