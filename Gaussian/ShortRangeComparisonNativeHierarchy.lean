module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Auxiliary finite-speed and comparison exponents for the original homogenization choices. -/

@[expose] public section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The original endpoint window, all three Duhamel clocks, and the
large-mask finite-speed event fit one strict hierarchy. The common
growth exponent leaves room for every polynomial coefficient in the
endpoint comparison. -/
theorem shortRange_original_comparison_hierarchy
    {ω₁ ωA εa : ℝ} (hω₁ : 0 < ω₁) (hεa : 0 < εa) (hSmall : εa ≤ ω₁/60)
    (hA : ω₁+3*εa < ωA) (hA₁ : ωA < 1) :
    let ε₂ := 4*εa
    let ωℓ := ω₁+3*εa
    let η := min εa (ωA-ωℓ)/256
    let ζ := ω₁/4
    let k := (ωℓ+ωA)/2
    let g := (k+ωA)/2
    let vEarly := 9*ω₁/10
    let vFinal := ω₁-ε₂
    let δ := min (ω₁/5) (4*(ωℓ-ω₁))
    0 < ε₂ ∧ ε₂ < ω₁ ∧ 2*ε₂ ≤ δ ∧ 0 < η ∧ 64*η ≤ εa ∧
    η < ζ ∧ ζ ≤ ωℓ ∧ ωℓ+η < k ∧ k < g ∧ g < ωA ∧ ωℓ ≤ 1 ∧
    vFinal ∈ Icc vEarly ω₁ ∧
    ∀ v ∈ Icc vEarly ω₁,
      0 < v ∧ η ≤ v ∧ ζ ≤ v+η ∧ v+3*η < ωℓ ∧ v+η+η < k := by
  intro ε₂ ωℓ η ζ k g vEarly vFinal δ
  have hℓA : ωℓ < ωA := hA
  have hη₀ : 0 < η := by
    unfold η
    exact div_pos (lt_min hεa (sub_pos.mpr hℓA)) (by norm_num)
  have hηa : 256*η ≤ εa := by
    have h := min_le_left εa (ωA-ωℓ)
    unfold η
    linarith only [h]
  have hηA : 256*η ≤ ωA-ωℓ := by
    have h := min_le_right εa (ωA-ωℓ)
    unfold η
    linarith only [h]
  have hδ : 2*ε₂ ≤ δ := by
    apply le_min
    · unfold ε₂; linarith only [hSmall,hω₁]
    · unfold ε₂ ωℓ; linarith only [hεa]
  have hTime : 0 < ε₂ ∧ ε₂ < ω₁ := by
    unfold ε₂
    constructor <;> linarith only [hεa,hSmall,hω₁]
  have hζ : η < ζ ∧ ζ ≤ ωℓ := by
    unfold ζ ωℓ
    constructor <;> linarith only [hηa,hSmall,hω₁,hεa]
  have hK : ωℓ+η < k := by
    unfold k
    linarith only [hηA,hη₀]
  have hg : k < g ∧ g < ωA := by
    dsimp only [g,k]
    constructor <;> linarith only [hℓA]
  have he : vFinal ∈ Icc vEarly ω₁ := by
    unfold vEarly vFinal ε₂
    exact ⟨by linarith only [hSmall,hω₁],by linarith only [hεa]⟩
  refine ⟨hTime.1,hTime.2,hδ,hη₀,by linarith only [hηa,hη₀],
    hζ.1,hζ.2,hK,hg.1,hg.2,(hℓA.trans hA₁).le,he,?_⟩
  intro v hv
  have hLower : 9*ω₁/10 ≤ v := hv.1
  have hUpper := hv.2
  dsimp only [ωℓ,ζ,k]
  refine ⟨by linarith only [hLower,hSmall,hω₁],by linarith only [hLower,hSmall,hω₁,hηa],
    by linarith only [hLower,hSmall,hω₁,hη₀],by linarith only [hUpper,hηa,hεa],
    by linarith only [hUpper,hηa,hηA,hℓA,hεa]⟩

end LevyProbe
