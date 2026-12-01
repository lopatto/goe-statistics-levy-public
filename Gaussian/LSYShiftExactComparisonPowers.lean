module

public import Gaussian.LSYShiftRatePowers
public import Gaussian.LSYShiftFrequencyCutoffs

/-! Choose the observation and inverse-heat scales in their required order. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped ContDiff

namespace LevyProbe

/-- First fix the inverse-heat loss, then the smooth frequency band, and
then the rank width and final power. The little-o error for the real
observed test is preserved for every fixed factorial order. -/
theorem exists_lsy_shift_exact_comparison_powers {k : ℕ}
    {δobs θ xRate zRate kernelRate cx cz V : ℝ}
    (hObs : 0 < δobs) (hθ : 0 < θ) (hX : 0 < xRate) (hZ : 0 < zRate)
    (hKernel : 0 < kernelRate) (hcx : 0 < cx) (hcz : 0 < cz) (hV : 0 ≤ V) :
    ∃ δ ρ η σ S : ℝ, 0 < δ ∧ δ < δobs ∧ δ < 1/2 ∧ 0 < ρ ∧ 0 < η ∧ 0 < σ ∧ 0 < S ∧
      let γ := ((k+1:ℕ):ℝ)*δ
      γ < θ ∧ ρ+η ≤ 1/4 ∧
      ρ+η+γ < kernelRate ∧ ρ+η+γ < zRate ∧ ρ+γ < xRate ∧
      ρ+γ < 2*Real.pi^2*cx*σ^2 ∧ ρ+γ < 2*Real.pi^2*cz*σ^2 ∧
      ∃ (χ : ℝ → ℝ) (κ : ℝ → ℂ),
        Measurable χ ∧ ContDiff ℝ ∞ (fun ξ => (χ ξ:ℂ)) ∧
        HasCompactSupport (fun ξ => (χ ξ:ℂ)) ∧
        (∀ ξ, χ ξ ∈ Icc (0:ℝ) 1) ∧ (∀ ξ, |ξ| ≤ σ → χ ξ = 1) ∧
        tsupport (fun ξ => (χ ξ:ℂ)) ⊆ Icc (-(2*σ)) (2*σ) ∧
        ContDiff ℝ ∞ κ ∧ (∀ ξ, χ ξ = 0 ∨ κ ξ = 1) ∧
        tsupport κ ⊆ Icc (-S) S ∧ 2*Real.pi^2*V*S^2 < η := by
  let η := min (1/8) (min zRate kernelRate/4)
  let K := ((k+1:ℕ):ℝ)
  let Δ := min δobs (θ/K)
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have hΔ : 0 < Δ := lt_min hObs (div_pos hθ hK)
  have hR := lt_min hZ hKernel
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₄ : η < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hηZ : η < zRate := by
    have h := min_le_right (1/8:ℝ) (min zRate kernelRate/4)
    linarith only [h,min_le_left zRate kernelRate,hZ]
  have hηK : η < kernelRate := by
    have h := min_le_right (1/8:ℝ) (min zRate kernelRate/4)
    linarith only [h,min_le_right zRate kernelRate,hKernel]
  obtain ⟨σ,S,hσ,hS,χ,κ,hχM,hχ,hχC,hχRange,hCut,hχSupp,hκ,hκCut,hκSupp,hκRate⟩ :=
    exists_lsy_shift_frequency_cutoffs hV hη
  obtain ⟨δ,ρ,hδ,hδΔ,hδHalf,hρ,hLimit,hKRate,hZRate,hXRate,hDampX,hDampZ⟩ :=
    exists_lsy_shift_rate_powers (k:=k) hΔ hη₄ hσ hcx hcz hX hηZ hηK
  have hγ : K*δ < θ := by
    have h := hδΔ.trans_le (min_le_right δobs (θ/K))
    exact ((lt_div_iff₀ hK).mp h).trans_eq' (mul_comm δ K)
  exact ⟨δ,ρ,η,σ,S,hδ,hδΔ.trans_le (min_le_left _ _),hδHalf,hρ,hη,hσ,hS,
    hγ,hLimit,hKRate,hZRate,hXRate,hDampX,hDampZ,
    χ,κ,hχM,hχ,hχC,hχRange,hCut,hχSupp,hκ,hκCut,hκSupp,hκRate⟩

end LevyProbe
