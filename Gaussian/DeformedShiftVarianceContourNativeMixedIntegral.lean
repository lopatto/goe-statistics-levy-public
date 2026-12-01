module

public import Gaussian.DeformedShiftVarianceContourArea
public import Gaussian.DeformedShiftVarianceContourMixedIntegral

/-! The actual mixed-sign horizontal terms admit the simple-pole
approximation under the native regularity assumptions. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem eventually_norm_deformedShiftVarianceContour_native_mixed_horizontal_le
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ {a b ε η ζ T M : ℝ}, Icc a b ⊆ Icc (E₀-r/2) (E₀+r/2) → Icc (-T) T ⊆ Icc a b →
        0 < ε → ε ≤ H → |η|=ε → |ζ|=ε → η≠ζ → 0 ≤ M →
        ∀ {f g : ℝ → ℂ}, Continuous f → Continuous g →
          (∀ x ∈ Icc a b, ‖f x‖ ≤ M) →
          (∀ y ∈ Icc a b, g y ≠ 0 → |y|+t ≤ T) →
          let z (x : ℝ) := (x:ℂ)+(η:ℂ)*Complex.I
          let w (x : ℝ) := (x:ℂ)+(ζ:ℂ)*Complex.I
          ‖(∫ y in Icc a b, ∫ x in Icc a b,
            f x*g y*deformedShiftVarianceContourWeightedPrimitive u t (z x) (w y))+
            (∫ y in Icc a b, ∫ x in Icc (-T) T,
              f x*g y*(((x-y:ℝ):ℂ)+((η-ζ:ℝ):ℂ)*Complex.I)⁻¹)‖ ≤
            M*(C+2*T/t)*(∫ y in Icc a b, ‖g y‖) := by
  intro H
  obtain ⟨C,hC,n₀,hNative⟩ := eventually_deformedShiftVarianceContour_native_horizontal hδ hA
  refine ⟨6*C,by positivity,n₀,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu a b ε η ζ T M hWindow hSub
    hε hH hη hζ hηζ hM f g hf hg hF hSupp z w
  obtain ⟨ht,hKernel⟩ := hNative n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  let S : Set ℂ := {z | z.im ≠ 0}
  let P (x y : ℝ) := deformedShiftVarianceContourWeightedPrimitive u t (z x) (w y)
  let K (p : ℂ × ℂ) := deformedShiftVarianceContourWeightedPrimitive u t p.1 p.2
  let Z (p : ℝ × ℝ) := (z p.1,w p.2)
  have hK : ContinuousOn K (S ×ˢ S) :=
    (differentiableOn_deformedShiftVarianceContourWeightedPrimitive hn₀ u ht).continuousOn
  have hZ : Continuous Z := by unfold Z z w; fun_prop
  have hMap : MapsTo Z (Icc a b ×ˢ Icc a b) (S ×ˢ S) := by
    intro p _
    refine ⟨?_,?_⟩
    · simpa [Z,z,S,Complex.mul_im] using abs_pos.mp (hη.symm ▸ hε)
    · simpa [Z,w,S,Complex.mul_im] using abs_pos.mp (hζ.symm ▸ hε)
  have hP : ContinuousOn (uncurry P) (Icc a b ×ˢ Icc a b) := by
    change ContinuousOn (K ∘ Z) _
    exact hK.comp hZ.continuousOn hMap
  change ‖(∫ y in Icc a b, ∫ x in Icc a b, f x*g y*P x y)+
    (∫ y in Icc a b, ∫ x in Icc (-T) T,
      f x*g y*(((x-y:ℝ):ℂ)+((η-ζ:ℝ):ℂ)*Complex.I)⁻¹)‖ ≤ _
  apply norm_deformedShiftVarianceContourMixedIntegral_add_innerPole_le
    (K:=P) ht hC.le hM (sub_ne_zero.mpr hηζ) hSub hf hg hF hSupp hP
  · intro x hx y hy
    have h := (hKernel (hWindow hx) (hWindow hy) hε hH hη hζ).2.1 hηζ
    have hEq : z x-w y = (((x-y:ℝ):ℂ)+((η-ζ:ℝ):ℂ)*Complex.I) := by
      unfold z w
      push_cast
      ring
    change ‖P x y+(z x-w y)⁻¹‖ ≤ C/t at h
    rwa [hEq] at h
  · intro x hx y hy
    exact (hKernel (hWindow hx) (hWindow hy) hε hH hη hζ).2.2

end LevyProbe
