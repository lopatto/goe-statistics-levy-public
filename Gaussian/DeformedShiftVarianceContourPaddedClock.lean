module

public import Gaussian.DeformedShiftVarianceContourNativeClock
public import Gaussian.LSYDeformedNativeProfileScales

/-! The independent deformed flow uses the exact Appendix C preimage
of the padded heat-profile test, including its growing physical cutoff.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

theorem eventually_log_le_deformedShiftVarianceContourHeatVariance_padded_clock
    {δ A ω₃ ω₁ ωℓ α ξ : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hω₁ : 0 < ω₁) (hα : 0 < α) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+α < ω₃) (hω₃ : ω₃ < 1) (hHeight : ξ+ω₃ ≤ 2*ω₁)
    {density : ℝ≥0} (hρ : 0 < density) (R : ℕ → ℝ)
    (hR : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^A ≤ R n) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/M n
    let time (n : ℕ) := Real.toNNReal (M n^(ω₁-1)/compression n)
    let cutoff (n : ℕ) := Real.toNNReal (M n^ωℓ/((n:ℝ)*(density:ℝ)))
    let r (n : ℕ) := M n^(ω₁+α-1)/compression n
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let t := (n:ℝ)^(ω₃-1)
      let ε := (n:ℝ)^(ξ-1)
      let f := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) (R n)
      let χ := scaledShiftCutoff (R n)
      ∀ (u : UpperEntries n) (r₀ η₀ : ℝ),
        0 < r₀ → r₀ ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ →
        (n:ℝ)^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 1 A →
        (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r₀^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        c*Real.log (n:ℝ) ≤ deformedShiftVarianceContourVariance u t f χ (-(3*R n)) (3*R n) ε (2*R n) := by
  intro M compression time cutoff r
  have hξ : ξ ≤ ω₁ := by linarith only [hGap,hHeight,hα]
  have hScales := eventually_lsy_nativePreimage_profile_scales hω₁ hα.le hJump hGap hω₃ hξ hρ 1 zero_lt_one
  apply eventually_log_le_deformedShiftVarianceContourHeatVariance_native_clock hδ hA hα hGap hω₃
    (b:=(2:ℝ)^ω₁) (κ:=1) (K:=(2:ℝ)^(ω₁+α)) zero_lt_one
    (Real.rpow_pos_of_pos (by norm_num) _) hHeight hρ time cutoff r R ?_ hR
  filter_upwards [hScales] with n hs
  obtain ⟨_,_,hCut,_,htLo,htHi,hrLo,hrHi,_,_,_,_⟩ := hs
  exact ⟨htLo,htHi,hCut,by simpa only [one_mul] using hrLo,hrHi⟩

end LevyProbe
