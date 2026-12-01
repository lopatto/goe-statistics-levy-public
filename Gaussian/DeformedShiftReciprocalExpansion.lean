module

public import Gaussian.DeformedShiftSchurCenter
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Centered quadratic expansion of the diagonal resolvent in LSY v4 (6.57). -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The quadratic Taylor polynomial and exact geometric remainder of the
negative reciprocal, around any nonzero reference denominator. -/
theorem neg_inv_eq_third_order {A a : ℂ} (hA : A ≠ 0) (ha : a ≠ 0) :
    -A⁻¹ = -a⁻¹ + (A-a)/a^2-(A-a)^2/a^3+(A-a)^3/(a^3*A) := by
  field_simp [hA,ha]
  ring

/-- The centered resolvent expansion includes the centered quadratic term
and centered exact cubic remainder. The remainder is integrable from
square integrability and the integrability of the inverse itself. -/
theorem ae_centered_neg_inv_eq_third_order
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℂ} (hAI : MemLp A 2 μ)
    (hInv : Integrable (fun w => -(A w)⁻¹) μ)
    (hA : ∀ᵐ w ∂μ, A w ≠ 0) (ha : (∫ w, A w ∂μ) ≠ 0) :
    let a := ∫ w, A w ∂μ
    let F (w : Ω) := -(A w)⁻¹
    let D (w : Ω) := A w-a
    let R (w : Ω) := D w^3/(a^3*A w)
    Integrable (fun w => D w^2) μ ∧ Integrable R μ ∧
      ∀ᵐ w ∂μ, F w-(∫ v, F v ∂μ) = D w/a^2 -
        (D w^2-(∫ v, D v^2 ∂μ))/a^3 + (R w-(∫ v, R v ∂μ)) := by
  intro a F D R
  let L₀ (_ : Ω) := -a⁻¹
  let L₁ (w : Ω) := D w/a^2
  let L₂ (w : Ω) := D w^2/a^3
  let L := L₀+L₁-L₂
  have hDI : MemLp D 2 μ := hAI.sub (memLp_const a)
  have hD₂ : Integrable (fun w => D w^2) μ := by
    have h := hDI.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    exact h.mono' (hDI.aestronglyMeasurable.pow 2) (ae_of_all _ fun w => by rw [norm_pow])
  have hL₀ : Integrable L₀ μ := integrable_const _
  have hL₁ : Integrable L₁ μ := (hDI.integrable (by norm_num)).div_const _
  have hL₂ : Integrable L₂ μ := hD₂.div_const _
  have hLI : Integrable L μ := (hL₀.add hL₁).sub hL₂
  have hExp : F =ᵐ[μ] L+R := by
    filter_upwards [hA] with w hw
    exact neg_inv_eq_third_order hw ha
  have hRae : F-L =ᵐ[μ] R := by
    filter_upwards [hExp] with w hw
    simpa only [Pi.sub_apply,Pi.add_apply,add_sub_cancel_left] using congrArg (fun z => z-L w) hw
  have hRI : Integrable R μ := (hInv.sub hLI).congr hRae
  have hD₀ : (∫ w, D w ∂μ) = 0 := by
    unfold D a
    rw [integral_sub (hAI.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hF : (∫ w, F w ∂μ) = -a⁻¹-(∫ w, D w^2 ∂μ)/a^3+(∫ w, R w ∂μ) := by
    rw [integral_congr_ae hExp, integral_add' hLI hRI]
    unfold L
    rw [integral_sub' (hL₀.add hL₁) hL₂, integral_add' hL₀ hL₁]
    simp only [L₀,L₁,L₂,integral_const,probReal_univ,one_smul,integral_div,hD₀,zero_div,add_zero]
  refine ⟨hD₂,hRI,?_⟩
  filter_upwards [hExp] with w hw
  rw [hw,hF]
  dsimp only [L,L₀,L₁,L₂,Pi.add_apply,Pi.sub_apply]
  ring

end LevyProbe
