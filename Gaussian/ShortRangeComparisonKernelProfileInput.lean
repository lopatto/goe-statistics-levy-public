module

public import Gaussian.ShortRangeComparisonProfileReplacement
public import Gaussian.ShortRangeComparisonKernelCauchyEnvelope
import Mathlib.Tactic.Positivity

/-! The actual early kernel profile from its selected finite bounds. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- The actual selected finite kernel's peak and inverse-square
bounds are the Cauchy profile input needed for the comparison
profile's point-source replacement. -/
theorem shortRange_actual_kernel_le_early_cauchy_profile
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (left right radius : ℕ) (ω : Ω) (source : Fin n)
    {s₁ mesh ρ R peak tail : ℝ} (hN : 0 < (n:ℝ)) (hTime : 0 < s₁) (hρ : 0 < ρ)
    (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail) (hMesh : mesh = ((n:ℝ)*ρ)⁻¹) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
    let ratio := max 1 (R/ρ)
    let C := max (peak*ρ*(1+ratio^2)) (2*tail/ρ)
    (∀ j, U 0 s₁ j source ≤ peak/((n:ℝ)*s₁)) →
    (∀ j, R*((n:ℝ)*s₁) < (Nat.dist j.val source.val:ℝ) →
      U 0 s₁ j source ≤ tail*((n:ℝ)*s₁)/(Nat.dist j.val source.val:ℝ)^2) →
    ∀ j, U 0 s₁ j source ≤ C*mesh*(s₁/(s₁^2+(mesh*((j.val:ℝ)-(source.val:ℝ)))^2)) := by
  intro U ratio C hPeaks hFar j
  have hRaw := shortRange_kernel_le_physical_cauchy_envelope hN hρ hTime
    (show 0 ≤ (Nat.dist j.val source.val:ℝ) by positivity) hPeak₀ hTail₀ hMesh (hPeaks j) (hFar j)
  have hD : |(j.val:ℝ)-(source.val:ℝ)| = (Nat.dist j.val source.val:ℝ) := by
    simpa [flatParticleGrid] using abs_flatParticleGrid_sub 0 1 (by norm_num) j source
  have hM : 0 < mesh := by rw [hMesh]; positivity
  have hEq : (mesh*(Nat.dist j.val source.val:ℝ))^2 =
      (mesh*((j.val:ℝ)-(source.val:ℝ)))^2 := by
    calc
      _ = |mesh*((j.val:ℝ)-(source.val:ℝ))|^2 := by rw [abs_mul,abs_of_pos hM,hD]
      _ = _ := sq_abs _
  dsimp only at hRaw
  rw [hEq] at hRaw
  exact hRaw

end LevyProbe
