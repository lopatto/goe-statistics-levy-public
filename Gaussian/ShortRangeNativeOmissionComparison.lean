module

public import Gaussian.ShortRangeOriginalForceBudgets
public import Gaussian.ShortRangeWindowComparison

/-! The sharp pointwise omitted drift applies to the actual two native paths.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual shortened and full paths agree initially and have the same
noise. A sharp omission bound on the rows removed from the force at positive
times gives the whole closed-window estimate (3.48). -/
theorem ae_shortRange_native_omission_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin n)) (start : Ω → Fin n → ℝ)
    (C Z X : Ω → DysonWindowPath n T) (m : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (good : Set Ω) {bound : ℝ} (hBound : 0 ≤ bound) :
    let hT₀ := NNReal.coe_nonneg T
    let N := (n:ℝ)
    let F (w : Ω) := shortRangeExteriorForcePath J ext N (Z w) (m w)
    (∀ᵐ w ∂P, ((start w,C w),Z w) ∈ dysonWindowSolutionGraph n hT₀) →
    (∀ᵐ w ∂P, AdditiveDriftWindowSolves hT₀ (shortRangeMaskedDysonRepulsion J N)
      (start w) (C w+dysonWindowSignalPrimitive hT₀ (F w)) (X w) ∧ ∀ t, StrictMono (X w t)) →
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ), 0 < t.val → ∀ i : Fin n, i ∉ ext →
      |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z w t i-Z w t j)⁻¹+m w t| ≤ bound) →
    ∀ᵐ w ∂P, w ∈ good →
      ‖X w-dysonWindowCenteredByRate hT₀ (Z w) (m w)‖ ≤ (T:ℝ)*bound := by
  intro hT₀ N F hFull hShort hReg
  filter_upwards [hFull,hShort,hReg] with w hZ hX hG hGood
  have hSimple (t : Icc (0:ℝ) (T:ℝ)) : Function.Injective (Z w t) := by
    have h := hZ.2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT₀ (Z w) t.property] at h
    exact h.injective
  have hError := norm_shortRangeExteriorForcePath_sub_full_le_of_positiveTime
    (NNReal.coe_pos.mpr hT) J ext N hSimple (m w) hBound (hG hGood)
  exact (norm_shortRangeWindow_sub_centered_le hT₀ J hJ ext hZ (m w) hX.1 hX.2).trans
    (mul_le_mul_of_nonneg_left hError hT₀)

end LevyProbe
