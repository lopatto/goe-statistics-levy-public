module

public import Gaussian.ShortRangeComparisonKernelProfileInput
public import Gaussian.ShortRangeComparisonProfileScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual reference replacement from the early selected Cauchy profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- The actual finite convolution is reduced to one fixed profile
value with the normalized LSY scale, using the actual kernel's early
finite peak and inverse-square bounds. -/
theorem shortRangeComparison_actual_profile_error_le_of_kernel_profile
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position force : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (source observer : Fin n)
    (origin : ℝ) {mesh rigidity : ℝ} (hRigid₀ : 0 ≤ rigidity)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hMesh : mesh = ((n:ℝ)*(density:ℝ))⁻¹)
    {s₀ s₁ t t₁ floor cap : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁)
    (hs₁ : s₁ ∈ Icc (0:ℝ) last) (ht : s₁ ≤ t)
    (h₁ : 0 < t₁) (hFloor : 0 < floor) (hWidth : s₁ ≤ Real.pi*(density:ℝ)*floor)
    (hAge : floor ≤ t-s₁+s₀) (hCap : t ≤ cap) (hClock : (density:ℝ)*cap ≤ (cutoff:ℝ))
    (ω : Ω) (hRigid : |position t ω observer-flatParticleGrid origin mesh observer| ≤ rigidity)
    {threshold peak tail growth K : ℝ} (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail)
    (hGrowth : 1 ≤ growth) (hK : 1 ≤ K)
    (hMeshScale : mesh ≤ K/(n:ℝ)) (hRigidityScale : rigidity ≤ K*growth*s₁) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
    let p := shortRangeKernelCauchyComparisonPaths path position force left right radius (n:ℝ)⁻¹ (n:ℝ)
      source origin mesh density cutoff s₀ s₁
    let ρ := (density:ℝ)
    let ratio := max 1 (threshold/ρ)
    let C := max (peak*ρ*(1+ratio^2)) (2*tail/ρ)
    let γFloor := Real.pi*ρ*floor
    let γCap := Real.pi*ρ*cap
    let BF := 3*Real.exp (2*(Real.pi+1))*(Real.pi⁻¹*γFloor⁻¹)
    let spaceConstant := 6*Real.exp (2*(Real.pi+1))/(Real.pi*γFloor^2)
    let timeConstant := (ρ/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/γFloor^2
    let ζ := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (flatParticleGrid origin mesh observer-flatParticleGrid origin mesh source)
    (∀ j, U 0 s₁ j source ≤ peak/((n:ℝ)*s₁)) →
    (∀ j, threshold*((n:ℝ)*s₁) < (Nat.dist j.val source.val:ℝ) →
      U 0 s₁ j source ≤ tail*((n:ℝ)*s₁)/(Nat.dist j.val source.val:ℝ)^2) →
    BF ≤ K/t₁ → C*(2+Real.log (γCap/s₁)) ≤ K*growth →
    s₁/γFloor ≤ K*(s₁/t₁) → spaceConstant ≤ K/t₁^2 → timeConstant ≤ K/t₁^2 →
    |(n:ℝ)⁻¹*p.value t ω observer-ζ| ≤ (16*K^4+K^3+K^2)*growth*(s₁/t₁)/((n:ℝ)*t₁) := by
  intro U p ρ ratio C γFloor γCap BF spaceConstant timeConstant ζ hEarly hFar hBF hShape hRatio hSpace hTime
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hρ : 0 < ρ := hDensity
  have hMesh₀ : 0 < mesh := by rw [hMesh]; positivity
  have hC : 0 ≤ C := by
    unfold C
    exact (show 0 ≤ peak*ρ*(1+ratio^2) by positivity).trans (le_max_left _ _)
  have hS := h₀.trans_le h₀₁
  have hSelected := shortRange_actual_kernel_le_early_cauchy_profile path left right radius ω source
    hn hS hρ hPeak₀ hTail₀ hMesh hEarly hFar
  have hNormalize : (n:ℝ)⁻¹*(n:ℝ)=1 := inv_mul_cancel₀ hn.ne'
  have hRaw := abs_shortRangeKernelCauchyComparisonPaths_profile_replacement_le path position force
    left right radius (inv_nonneg.mpr hn.le) hn hNormalize source origin hMesh₀ hS hC hFloor
    hDensity hCutoff hWidth hClock h₀ h₀₁ hs₁ ht hAge hCap ω observer hRigid hSelected
  have hF : 0 < γFloor := by unfold γFloor; positivity
  have hSpan : floor ≤ cap := by linarith only [hCap,hAge,h₀₁]
  have hWidthCap : s₁ ≤ γCap := hWidth.trans (mul_le_mul_of_nonneg_left hSpan (by positivity))
  have hLog : 0 ≤ Real.log (γCap/s₁) := Real.log_nonneg ((le_div_iff₀ hS).mpr (by simpa using hWidthCap))
  have hShape₀ : 0 ≤ C*(2+Real.log (γCap/s₁)) := by positivity
  have hScale := shortRangeComparison_profile_error_from_scale hn hS h₁ hK hGrowth
    (show 0 ≤ BF by unfold BF; positivity) hShape₀ hS.le hF
    (show 0 ≤ spaceConstant by unfold spaceConstant; positivity)
    (show 0 ≤ timeConstant by unfold timeConstant; positivity) hRigid₀ (sub_nonneg.mpr h₀₁)
    hMeshScale hBF hShape hRatio hSpace hTime hRigidityScale (sub_le_self _ h₀.le)
  refine hRaw.trans ?_
  change mesh*(16*BF*C*(s₁/γFloor)*(2+Real.log (γCap/s₁))+
    spaceConstant*rigidity+timeConstant*(s₁-s₀)) ≤ _
  rw [show 16*BF*C*(s₁/γFloor)*(2+Real.log (γCap/s₁)) =
    16*BF*(C*(2+Real.log (γCap/s₁)))*(s₁/γFloor) by ring]
  exact hScale

end LevyProbe
