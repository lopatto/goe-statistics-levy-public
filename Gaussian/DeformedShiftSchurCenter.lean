module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact centering of the deformed Schur deletion response in LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Second-order Schur expansion with an exact geometric remainder. -/
theorem inv_mul_one_add_eq_schur_center_expansion {A B m b : ℂ}
    (hA : A ≠ 0) (hm : m ≠ 0) :
    A⁻¹ * (1+B) =
      (1+b)/m + (B-b)/m - (1+b)*(A-m)/m^2 -
        ((A-m)*(B-b))/m^2 + ((A-m)^2*(1+B)/A)/m^2 := by
  field_simp [hA, hm]
  ring

/-- Centering the Schur deletion response produces a negative mixed-product
term and the exact second-order remainder. -/
theorem ae_centered_inv_mul_one_add_eq_schur_center_expansion
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℂ} (hAI : Integrable A μ) (hBI : Integrable B μ)
    (hA : ∀ᵐ w ∂μ, A w ≠ 0) (hm : (∫ w, A w ∂μ) ≠ 0) :
    let m := ∫ w, A w ∂μ
    let b := ∫ w, B w ∂μ
    let A₀ (w : Ω) := A w - m
    let B₀ (w : Ω) := B w - b
    let U (w : Ω) := A₀ w * B₀ w
    let V (w : Ω) := (A₀ w)^2*(1+B w)/A w
    let F (w : Ω) := (A w)⁻¹ * (1+B w)
    Integrable U μ → Integrable V μ →
      Integrable F μ ∧ ∀ᵐ w ∂μ, F w - (∫ u, F u ∂μ) =
        B₀ w / m - (1+b)*A₀ w / m^2 -
          (U w - ∫ u, U u ∂μ)/m^2 + (V w - ∫ u, V u ∂μ)/m^2 := by
  intro m b A₀ B₀ U V F hUI hVI
  let L₀ (_ : Ω) := (1+b)/m
  let L₁ (w : Ω) := B₀ w/m
  let L₂ (w : Ω) := (1+b)*A₀ w/m^2
  let L₃ (w : Ω) := U w/m^2
  let L₄ (w : Ω) := V w/m^2
  let L := L₀ + L₁ - L₂ - L₃ + L₄
  have hAB : F =ᵐ[μ] L := by
    filter_upwards [hA] with w hw
    exact inv_mul_one_add_eq_schur_center_expansion hw hm
  have hA₀I : Integrable A₀ μ := hAI.sub (integrable_const _)
  have hB₀I : Integrable B₀ μ := hBI.sub (integrable_const _)
  have hL₀ : Integrable L₀ μ := integrable_const _
  have hL₁ : Integrable L₁ μ := hB₀I.div_const _
  have hL₂ : Integrable L₂ μ := (hA₀I.const_mul _).div_const _
  have hL₃ : Integrable L₃ μ := hUI.div_const _
  have hL₄ : Integrable L₄ μ := hVI.div_const _
  have hLI : Integrable L μ := ((((hL₀.add hL₁).sub hL₂).sub hL₃).add hL₄)
  have hA₀ : (∫ w, A₀ w ∂μ) = 0 := by
    unfold A₀ m
    rw [integral_sub hAI (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hB₀ : (∫ w, B₀ w ∂μ) = 0 := by
    unfold B₀ b
    rw [integral_sub hBI (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hF : (∫ w, F w ∂μ) = (1+b)/m - (∫ w, U w ∂μ)/m^2 + (∫ w, V w ∂μ)/m^2 := by
    rw [integral_congr_ae hAB]
    unfold L
    rw [integral_add' (((hL₀.add hL₁).sub hL₂).sub hL₃) hL₄,
      integral_sub' ((hL₀.add hL₁).sub hL₂) hL₃, integral_sub' (hL₀.add hL₁) hL₂,
      integral_add' hL₀ hL₁]
    simp only [L₀,L₁,L₂,L₃,L₄,integral_const, probReal_univ, one_smul, integral_div,
      integral_const_mul, hA₀, hB₀, mul_zero, zero_div, add_zero, sub_zero]
  refine ⟨hLI.congr hAB.symm, ?_⟩
  filter_upwards [hAB] with w hw
  rw [hw, hF]
  dsimp only [L,L₀,L₁,L₂,L₃,L₄,Pi.add_apply,Pi.sub_apply]
  ring

end LevyProbe
