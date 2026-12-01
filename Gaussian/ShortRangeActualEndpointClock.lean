module

public import Gaussian.ShortRangeActualCutoffEndpoint
public import Gaussian.ShortRangeEndpointErrorScale
public import Gaussian.ShortRangeEndpointReferenceClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized actual kernel comparison at the common reference clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LevyProbe

/-- The actual selected kernel is compared to the cutoff density at
the fixed reference time, uniformly over eligible observations of
that same long squared-average window. -/
theorem abs_shortRangeActualKernel_entry_sub_reference_le_of_average
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position : ℝ → Ω → Fin n → ℝ) (left right cutoffRadius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (ω : Ω) (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ t : Icc (0 : ℝ) last, position t.val ω = path ω t)
    (row source : Fin n) {radius : ℕ} (hRadius : 0 < radius) (origin : ℝ) {mesh N meshConstant : ℝ}
    (hMesh : 0 ≤ mesh) (hN : 0 < N) (hMeshC : 0 ≤ meshConstant) (hMeshN : mesh ≤ meshConstant/N)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {T t₁ t₂ R peak tail power avgConstant M M' farConstant : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₂₁ : t₂ ≤ t₁/6)
    (hWindow : T ∈ Icc (t₁-t₂) (t₁+t₂)) (hLast : 2*t₁ ≤ last)
    (hCutoffT : t₁+t₂ ≤ (cutoff:ℝ)) (hClock : (density:ℝ)*(t₁+t₂) ≤ (cutoff:ℝ))
    (hR : 0 ≤ R) (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail)
    (hPower : 0 ≤ power) (hAvgC : 0 ≤ avgConstant)
    (hGuard : 2*R*(N*t₂) ≤ (radius:ℝ))
    (hNear : (radius:ℝ) ≤ 2*(N*t₁)*Real.sqrt (t₂/t₁))
    (hTailRadius : (N*t₂)/(radius:ℝ) ≤ Real.sqrt (t₂/t₁))
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hFarC : 0 ≤ farConstant)
    (hFarSize : M+M' ≤ farConstant/(N*t₁)) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius scale (path ω))
    let grid := flatParticleGrid (n := n) origin mesh
    let near := shortRangeIndexBlock row radius
    let ξ := grid row-grid source
    let L := max (peak*(1+(max 1 (2*R))^2)) (4*tail)*Real.pi*(1+1/(N*t₂))
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density:ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density:ℝ))^2
    let Cclock := ((density:ℝ)/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*(density:ℝ))^2
    (∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j, U u T row j ≤ peak/(N*(T-u))) →
    (∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j, R*(N*(T-u)) < (Nat.dist row.val j.val:ℝ) →
      U u T row j ≤ tail*(N*(T-u))/(Nat.dist row.val j.val:ℝ)^2) →
    (∀ j ∈ near, (∫ u in (t₁/2)..(2*t₁), (U 0 u j source - mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal u) density cutoff (grid j-grid source))^2) /
      (2*t₁-t₁/2) ≤ avgConstant*power/(N*t₁)^2) →
    (∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j ∈ Finset.univ \ near, |U 0 u j source| ≤ M) →
    |mesh*truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff ξ| ≤ M' →
    |U 0 T row source - mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t₁) density cutoff ξ| ≤
      ((L*Real.sqrt (2*avgConstant))*Real.sqrt (power/(t₂/t₁)) +
        (8*meshConstant*C*(1+meshConstant)+4*tail*farConstant+4*meshConstant*Cclock)*
          Real.sqrt (t₂/t₁))/(N*t₁) := by
  intro U grid near ξ L C Cclock hPeak hTail hAvg hFarValue hRef
  have hHalf : 0 < t₁/2 := half_pos h₁
  have hFirst : t₁/2 ≤ T-2*t₂ := by linarith only [hWindow.1,h₂₁]
  have hEnd : T-t₂ ≤ 2*t₁ := by linarith only [hWindow.2,h₁]
  have hT : T ≤ last := (show T ≤ 2*t₁ by linarith only [hWindow.2,h₂₁,h₁]).trans hLast
  have hTcut : T ≤ (cutoff:ℝ) := hWindow.2.trans hCutoffT
  have hL : 0 ≤ L := by
    unfold L
    exact mul_nonneg (mul_nonneg
      ((by positivity : 0 ≤ peak*(1+(max 1 (2*R))^2)).trans (le_max_left _ _)) Real.pi_pos.le)
      (by positivity)
  have hC : 0 ≤ C := by unfold C truncatedCauchyTimeDerivativeConstant; positivity
  have hClock₀ : 0 ≤ Cclock := by unfold Cclock; positivity
  have ht₂₁ : t₂ ≤ t₁ := by linarith only [h₁,h₂₁]
  have hRaw := abs_shortRangeActualKernel_entry_sub_cutoffDensity_le_of_average path position
    left right cutoffRadius hScale ω hDistinct hPosition row source hRadius origin hMesh hN hDensity
    h₂ hHalf hFirst hEnd hLast hT hTcut hR hPeak₀ hTail₀ hGuard hM hM'
    hPeak hTail hAvg hFarValue hRef
  have hErr := shortRange_endpoint_error_le_from_average hN h₁ h₂ ht₂₁ hFirst
    (Nat.cast_pos.mpr hRadius) hMesh hL hC hTail₀ hPower hAvgC hMeshC hFarC
    hMeshN hFarSize (le_rfl (a := avgConstant*power/(N*t₁)^2)) hNear hTailRadius
  have hCur := hRaw.trans hErr
  have hTimeChange := abs_shortRange_endpoint_density_clock_sub_le hN h₁ h₂.le
    (by linarith only [h₁,h₂₁] : t₂ ≤ t₁/2) hWindow hMesh hMeshN hDensity hCutoff hClock ξ
  have hRatio : t₂/t₁ ≤ Real.sqrt (t₂/t₁) := by
    have hA₀ := (div_pos h₂ h₁).le
    have hA := (div_le_one h₁).mpr ht₂₁
    have hs : Real.sqrt (t₂/t₁) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA
    have q := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (t₂/t₁))
    rwa [mul_one,← pow_two,Real.sq_sqrt hA₀] at q
  have hTimeChange' := hTimeChange.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ 4*meshConstant*Cclock))
    (by positivity : 0 ≤ N*t₁))
  refine ((abs_sub_le _ (mesh*truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff ξ) _).trans
    (add_le_add hCur hTimeChange')).trans_eq ?_
  dsimp only at *
  simp only [div_eq_mul_inv]
  ring

end LevyProbe
