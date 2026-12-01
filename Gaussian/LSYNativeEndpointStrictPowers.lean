module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A strict simultaneous choice of the original native endpoint powers. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The original separation (0<ω₁<ω₀/2), with (ω₀≤1), supplies
one explicit choice of the source mask and reference exponents. The
smaller near truncation preserves both the entry gain and the medium
tail gain. The same choice leaves every strict native omission reserve. -/
theorem lsy_native_strict_endpoint_powers {ω₀ ω₁ : ℝ}
    (hω₀ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/2) :
    let gap := ω₀/2-ω₁
    let εa := min (ω₁/120) (gap/64)
    let ωℓ := ω₁+3*εa
    let ωA := (ωℓ+ω₀/2)/2
    let ωW := (ωA+ω₀/2)/2
    let η := min εa (ωA-ωℓ)/256
    let ξ := η/2
    let εcut := εa/2
    let εb := εa/4
    let εB := εa/2
    let ωref := ω₀-gap/4
    0 < εa ∧ εa ≤ ω₁/60 ∧ ω₁ < ωℓ ∧ ωℓ < ωA ∧ ωA < ωW ∧ ωW < ω₀/2 ∧ ωA < 1 ∧
    0 < η ∧ 0 < ξ ∧ ξ < η ∧ ξ < 1/4 ∧ ξ < ωℓ ∧ 2*max ξ ωA < ω₀ ∧
    0 < εb ∧ εb < εcut ∧ 3*η < εcut ∧ ξ < εcut ∧ εcut+ξ < εa ∧
    ω₁+εcut < ωℓ ∧ ω₁+εcut < ωA-εB ∧
    0 < ωref ∧ ωref < ω₀ ∧
    ω₁+ωA+ξ < ωref ∧ ω₁+ξ < ωℓ ∧ ω₁+ξ < (1+ωref)/4 := by
  intro gap εa ωℓ ωA ωW η ξ εcut εb εB ωref
  have hGap : 0 < gap := sub_pos.mpr hSep
  have hGapEq : ω₀/2-ω₁ = gap := rfl
  have hε : 0 < εa := lt_min (div_pos hω₁ (by norm_num)) (div_pos hGap (by norm_num))
  have hε₁ : εa ≤ ω₁/120 := min_le_left _ _
  have hεgap : εa ≤ gap/64 := min_le_right _ _
  have hℓ : ω₁ < ωℓ := by unfold ωℓ; linarith only [hε]
  have hℓ₀ : ωℓ < ω₀/2 := by unfold ωℓ; linarith only [hGapEq,hGap,hεgap]
  have hℓA : ωℓ < ωA := by unfold ωA; linarith only [hℓ₀]
  have hA₀ : ωA < ω₀/2 := by unfold ωA; linarith only [hℓ₀]
  have hAW : ωA < ωW := by unfold ωW; linarith only [hA₀]
  have hW₀ : ωW < ω₀/2 := by unfold ωW; linarith only [hA₀]
  have hη : 0 < η := div_pos (lt_min hε (sub_pos.mpr hℓA)) (by norm_num)
  have hηε : η ≤ εa/256 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hξ : 0 < ξ := half_pos hη
  have hξε : ξ ≤ εa/512 := by unfold ξ; linarith only [hηε]
  have hξℓ : ξ < ωℓ := by linarith only [hξε,hε₁,hω₁,hℓ]
  have hξA : ξ < ωA := hξℓ.trans hℓA
  have hRef : 0 < ωref := by unfold ωref; linarith only [hGapEq,hGap,hω₁]
  have hTime : ω₁+ωA+ξ < ωref := by
    unfold ωA ωℓ ωref
    linarith only [hGapEq,hGap,hεgap,hξε]
  have hCut : ω₁+ξ < ωℓ := by unfold ωℓ; linarith only [hε,hξε]
  have hHeight : ω₁+ξ < (1+ωref)/4 := by
    unfold ωref
    linarith only [hω₀,hGapEq,hGap,hεgap,hξε]
  have hSource : ω₁+εcut < ωA-εB := by
    unfold εcut εB ωA ωℓ
    linarith only [hGapEq,hGap,hε]
  refine ⟨hε,by linarith only [hε₁,hω₁],hℓ,hℓA,hAW,hW₀,by linarith only [hA₀,hω₀],
    hη,hξ,half_lt_self hη,by linarith only [hξε,hε₁,hSep,hω₀],hξℓ,?_,
    div_pos hε (by norm_num),by unfold εb εcut; linarith only [hε],
    by unfold εcut; linarith only [hηε,hε],by unfold εcut; linarith only [hξε,hε],
    by unfold εcut; linarith only [hξε,hε],by unfold εcut ωℓ; linarith only [hε],
    hSource,hRef,by unfold ωref; linarith only [hGap],hTime,hCut,hHeight⟩
  rw [max_eq_right hξA.le]
  linarith only [hA₀]

end LevyProbe
