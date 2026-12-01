module

public import Gaussian.DysonPaddedCentralRanks
public import Gaussian.DysonPaddedCenteredTrace
public import Gaussian.DysonPaddedNormalizedWindow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact center and density matching in the normalized common rank chart. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The center remains at zero, and its exact derivative gives the same
normalized density after dimension compression. The native center label
can be an arbitrary real label in the original chart. -/
theorem dysonPaddedLabel_center_derivative {n : ℕ}
    {i₀ ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ} (hF₀ : f i₀ = 0)
    (hF : HasDerivAt f ((((n+1:ℕ):ℝ))*ρ)⁻¹ i₀) :
    let a := dysonPaddedEnergyScale n
    let ψ (v : ℝ) := a*f (v-(n:ℝ)+i₀)
    ψ (n:ℝ) = 0 ∧ HasDerivAt ψ ((((2*n+1:ℕ):ℝ))*ρ)⁻¹ (n:ℝ) := by
  intro a ψ
  let τ (v : ℝ) := v-(n:ℝ)+i₀
  have hτ : HasDerivAt τ 1 (n:ℝ) := ((hasDerivAt_id' (n:ℝ)).sub_const (n:ℝ)).add_const _
  have hTime : τ (n:ℝ) = i₀ := by dsimp [τ]; ring
  have hF' : HasDerivAt f ((((n+1:ℕ):ℝ))*ρ)⁻¹ (τ (n:ℝ)) := hTime ▸ hF
  have hDeriv : HasDerivAt ψ (a*((((n+1:ℕ):ℝ))*ρ)⁻¹) (n:ℝ) := by
    simpa only [Function.comp_def,mul_one] using ((hF'.comp _ hτ).const_mul a)
  have hScale : a*((((n+1:ℕ):ℝ))*ρ)⁻¹ = ((((2*n+1:ℕ):ℝ))*ρ)⁻¹ := by
    unfold a dysonPaddedEnergyScale
    have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
    field_simp
  change a*f (τ (n:ℝ)) = 0 ∧ _
  rw [hTime,hF₀,mul_zero,← hScale]
  exact ⟨rfl,hDeriv⟩

namespace DysonPaddedPairWindow

/-- The energy shift matching both initial centers is affine in the
interpolation label, and it commutes exactly with compressing the full
padded array. -/
theorem normalizedStart_eq_affineCenteredInputs {n : ℕ} {Ω : Type*}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (e : Bool → ℝ) (α : Icc (0:ℝ) 1) (p : Ω × DysonPaddedBrownianSamples n) :
    let a := dysonPaddedEnergyScale n
    let pad (b : Bool) := dysonPaddedCenteredInput (center b) (dysonPaddedAdaptiveOuter outer (d b p.1))
      gap (e b) (d b p.1)
    normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d)
        (-a*(α.val*e true+(1-α.val)*e false)) α p =
      dysonInterpolateInitial α.val (pad true) (pad false) := by
  intro a pad
  funext i
  dsimp only [pad]
  unfold normalizedStart dysonPaddedPairStart dysonInterpolateInitial dysonPaddedCenteredInput
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  dsimp only [a]
  ring

end DysonPaddedPairWindow
end LevyProbe
