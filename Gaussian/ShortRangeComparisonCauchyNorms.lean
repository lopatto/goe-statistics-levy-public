module

public import Gaussian.TruncatedCauchyLocalizedDerivativeNorms
public import Gaussian.ShortRangeComparisonScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cutoff Cauchy smoothing yields the analytic bracket envelopes at the true elapsed time. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual shifted smoothing inherits the minimum of its initial
peak and total mass bounds, with any spatial derivative order. -/
theorem abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_shiftedTime {n : ℕ}
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t L : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (ht : s₁ ≤ t)
    (hRate : 2*(t-s₁+s₀)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1) ≤ L)
    (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    (hGrid : mesh ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (w : Fin n → ℝ) (hW : ∀ j, 0 ≤ w j) {W mass : ℝ} (hW₀ : 0 ≤ W) (hMass₀ : 0 ≤ mass)
    (hPeak : ∀ j, w j ≤ W/s₁) (hMass : mesh*(∑ j, w j) ≤ mass) (k : ℕ) (x : ℝ) :
    let age := t-s₁+s₀
    let base := Real.pi*(density:ℝ)
    let K := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*max (2*W) (mass/(Real.pi*base))
    |iteratedDeriv k (truncatedCauchyGridSmoothing (Real.toNNReal age) density cutoff origin mesh w) x| ≤
      K/((t+s₁)*age^k) := by
  intro age base K
  let τ := Real.toNNReal age
  let γ := Real.toNNReal (Real.pi*(density:ℝ)*(τ:ℝ))
  let A := 3*Real.exp (2*(τ:ℝ)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1))*((k.factorial:ℝ)/(γ:ℝ)^k)
  let B := 3*Real.exp L*((k.factorial:ℝ)/base^k)
  let H := max (2*W) (mass/(Real.pi*base))
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  have hBase : 0 < base := by unfold base; exact mul_pos Real.pi_pos (by exact_mod_cast hDensity)
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hτEq : (τ:ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hγEq : (γ:ℝ) = base*age := by
    dsimp only [γ]
    rw [hτEq,Real.coe_toNNReal _ (mul_nonneg hBase.le hAge.le)]
  have hγ : 0 < (γ:ℝ) := hγEq ▸ mul_pos hBase hAge
  have hA₀ : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hH : 0 ≤ H := (mul_nonneg (by norm_num) hW₀).trans (le_max_left _ _)
  have hA : A ≤ B/age^k := by
    unfold A B
    rw [hτEq,hγEq,mul_pow]
    calc
      _ ≤ 3*Real.exp L*((k.factorial:ℝ)/(base^k*age^k)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRate) (by norm_num)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv]; ring
  have hRatio : mesh/(γ:ℝ) ≤ 1 := (div_le_one hγ).mpr (hγEq ▸ hGrid)
  have hLeft : A*(W/s₁)*(1+mesh/(γ:ℝ)) ≤ (B/age^k*H)*s₁⁻¹ := by
    calc
      _ ≤ A*(W/s₁)*2 := mul_le_mul_of_nonneg_left (by linarith only [hRatio])
        (mul_nonneg hA₀ (div_nonneg hW₀ h₁.le))
      _ = (A*(2*W))*s₁⁻¹ := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hA (le_max_left _ _) (by positivity) (div_nonneg hB (pow_nonneg hAge.le _))) (inv_nonneg.mpr h₁.le)
  have hRight : A*(Real.pi⁻¹*(γ:ℝ)⁻¹)*(mesh*(∑ j, w j)) ≤ (B/age^k*H)*age⁻¹ := by
    calc
      _ ≤ A*(Real.pi⁻¹*(γ:ℝ)⁻¹)*mass := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = (A*(mass/(Real.pi*base)))*age⁻¹ := by rw [hγEq]; simp only [div_eq_mul_inv,mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hA (le_max_right _ _) (div_nonneg hMass₀ (mul_nonneg Real.pi_pos.le hBase.le))
          (div_nonneg hB (pow_nonneg hAge.le _))) (inv_nonneg.mpr hAge.le)
  have hRaw := abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_min hτ hDensity hCutoff origin hMesh w
    (div_nonneg hW₀ h₁.le) hW hPeak k x
  have hRaw' : |iteratedDeriv k (truncatedCauchyGridSmoothing τ density cutoff origin mesh w) x| ≤
      min (A*(W/s₁)*(1+mesh/(γ:ℝ))) (A*(Real.pi⁻¹*(γ:ℝ)⁻¹)*(mesh*(∑ j,w j))) := hRaw
  have hMin := min_inv_initial_smoothingTime_le h₀ h₁ (le_refl s₁)
    (by linarith only [h₁] : s₁ ≤ 2*s₁) ht
  have hBH : 0 ≤ B/age^k*H := mul_nonneg (div_nonneg hB (pow_nonneg hAge.le _)) hH
  calc
    _ ≤ min ((B/age^k*H)*s₁⁻¹) ((B/age^k*H)*age⁻¹) := hRaw'.trans (min_le_min hLeft hRight)
    _ = (B/age^k*H)*min s₁⁻¹ age⁻¹ := (mul_min_of_nonneg _ _ hBH).symm
    _ ≤ (B/age^k*H)*(4/(t+s₁)) := mul_le_mul_of_nonneg_left hMin hBH
    _ = _ := by dsimp only [K,H,B]; simp only [div_eq_mul_inv,mul_inv]; ring

/-- The derivative mass on rigid observation sites is of order `age⁻ᵏ`.
Only the observed bulk sites must be near the original flat grid. -/
theorem mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_on_le_shiftedTime {n : ℕ}
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t L : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t)
    (hRate : 2*(t-s₁+s₀)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1) ≤ L)
    (core : Finset (Fin n)) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    (hGrid : mesh ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (w z : Fin n → ℝ) (hW : ∀ j, 0 ≤ w j) {mass : ℝ} (hMass : mesh*(∑ j, w j) ≤ mass)
    (hRigid : ∀ i ∈ core, |z i-flatParticleGrid origin mesh i| ≤ Real.pi*(density:ℝ)*(t-s₁+s₀)) (k : ℕ) :
    let age := t-s₁+s₀
    let base := Real.pi*(density:ℝ)
    mesh*(∑ i ∈ core, |iteratedDeriv k
      (truncatedCauchyGridSmoothing (Real.toNNReal age) density cutoff origin mesh w) (z i)|) ≤
      (18*Real.exp L*((k.factorial:ℝ)/base^k)*mass)/age^k := by
  intro age base
  let τ := Real.toNNReal age
  let γ := Real.toNNReal (Real.pi*(density:ℝ)*(τ:ℝ))
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  have hBase : 0 < base := by unfold base; exact mul_pos Real.pi_pos (by exact_mod_cast hDensity)
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hτEq : (τ:ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hγEq : (γ:ℝ) = base*age := by
    dsimp only [γ]
    rw [hτEq,Real.coe_toNNReal _ (mul_nonneg hBase.le hAge.le)]
  have hγ : 0 < (γ:ℝ) := hγEq ▸ mul_pos hBase hAge
  have hRatio : mesh/(γ:ℝ) ≤ 1 := (div_le_one hγ).mpr (hγEq ▸ hGrid)
  have hMass₀ : 0 ≤ mass := (mul_nonneg hMesh (Finset.sum_nonneg fun i _ => hW i)).trans hMass
  have h := mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_on_le hτ hDensity hCutoff
    core origin hMesh w z hW (fun i hi => hτEq ▸ hRigid i hi) k
  refine h.trans ?_
  change (9*Real.exp (2*(τ:ℝ)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1))*((k.factorial:ℝ)/(γ:ℝ)^k))*
    (1+mesh/(γ:ℝ))*(mesh*(∑ j,w j)) ≤ _
  rw [hτEq]
  calc
    _ ≤ (9*Real.exp L*((k.factorial:ℝ)/(γ:ℝ)^k))*2*mass := by
      apply mul_le_mul _ hMass (mul_nonneg hMesh (Finset.sum_nonneg fun i _ => hW i)) (by positivity)
      apply mul_le_mul _ (by linarith only [hRatio]) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRate) (by norm_num)) (by positivity)
    _ = _ := by rw [hγEq,mul_pow]; simp only [div_eq_mul_inv,mul_inv]; ring

end LevyProbe
