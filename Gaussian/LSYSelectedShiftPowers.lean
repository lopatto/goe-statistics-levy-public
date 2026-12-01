module

public import Gaussian.LSYNativeEndpointStrictPowers
import Mathlib.Tactic.Linarith

/-! The selected row gains leave room for a smooth cutoff and microscopic observations. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The original strict selector supplies a smooth cutoff strictly inside the
near block. Every observation exponent at most half the time exponent is
allowed by the common shift estimate. -/
theorem lsy_native_strict_selected_shift_powers {ω₀ ω₁ : ℝ}
    (hω₀ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) :
    let gap := ω₀/2-ω₁
    let εa := min (ω₁/120) (gap/64)
    let ωℓ := ω₁+3*εa
    let ωA := (ωℓ+ω₀/2)/2
    let η := min εa (ωA-ωℓ)/256
    let ξ := η/2
    let εcut := εa/2
    let κ := εcut/2
    0 < κ ∧ κ < εcut ∧ 0 ≤ ξ ∧ ξ < κ ∧
      ξ < ω₁/2 ∧ (∀ εobs ≤ ω₁/2, ξ+εobs < ω₁) ∧
      κ+2*ξ < ω₁ ∧ κ < ω₀-2*(ω₁+κ) ∧ 2*(ω₁+εcut) ≤ ω₀ := by
  intro gap εa ωℓ ωA η ξ εcut κ
  obtain ⟨hε,hε₁,hℓ,hℓA,hAW,hW₀,_,hη,hξ,_,_,_,_,_,_,hηCut,_,_,hWindow,_⟩ :=
    lsy_native_strict_endpoint_powers hω₀ hω₁ hSep
  change 0 < εa at hε
  change εa ≤ ω₁/60 at hε₁
  change 0 < ξ at hξ
  change 3*η < εcut at hηCut
  change ω₁+εcut < ωℓ at hWindow
  have hξCut : 6*ξ < εcut := by unfold ξ; linarith only [hηCut]
  have hWindow' : 2*(ω₁+εcut) ≤ ω₀ := by linarith only [hWindow,hℓA,hAW,hW₀]
  have hCut₁ : εcut ≤ ω₁/120 := by unfold εcut; linarith only [hε₁]
  have hCut : 0 < εcut := half_pos hε
  have hObs : ξ < ω₁/2 := by linarith only [hξCut,hCut₁,hω₁]
  refine ⟨half_pos hCut,half_lt_self hCut,hξ.le,?_,hObs,?_,?_,?_,hWindow'⟩
  · unfold κ
    linarith only [hξCut,hCut]
  · intro εobs hObs'
    linarith only [hObs,hObs']
  · unfold κ
    linarith only [hξCut,hCut₁,hω₁]
  · unfold κ
    linarith only [hCut,hWindow']

end LevyProbe
