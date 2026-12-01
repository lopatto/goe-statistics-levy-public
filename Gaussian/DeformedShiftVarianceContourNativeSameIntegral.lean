module

public import Gaussian.DeformedShiftVarianceContourArea
public import Gaussian.DeformedShiftVarianceContourHorizontalIntegral

/-! The two same-sign lower horizontal pairings are uniformly bounded
under exactly the native bulk regularity hypotheses. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

set_option maxHeartbeats 350000 in
theorem eventually_norm_deformedShiftVarianceContour_same_horizontal_le
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ {a b η M : ℝ}, Icc a b ⊆ Icc (E₀-r/2) (E₀+r/2) →
        0 < |η| → |η| ≤ H → 0 ≤ M →
        ∀ {f g : ℝ → ℂ}, Continuous f → Continuous g →
          (∀ x ∈ Icc a b, ‖f x‖ ≤ M) →
          let z (x : ℝ) := (x:ℂ)+(η:ℂ)*Complex.I
          ‖∫ y in Icc a b, ∫ x in Icc a b,
            f x*g y*deformedShiftVarianceContourWeightedPrimitive u t (z x) (z y)‖ ≤
            M*C*(∫ y in Icc a b, ‖g y‖) := by
  intro H
  obtain ⟨C,hC,n₀,hNative⟩ := eventually_deformedShiftVarianceContour_native_horizontal hδ hA
  refine ⟨6*C,by positivity,n₀,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu a b η M hWindow hη hH hM
    f g hf hg hF z
  obtain ⟨ht,hKernel⟩ := hNative n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₀ ht₁ hu
  let S : Set ℂ := {z | z.im ≠ 0}
  let P (x y : ℝ) := deformedShiftVarianceContourWeightedPrimitive u t (z x) (z y)
  have hZ : Continuous z := by unfold z; fun_prop
  have hZn (x : ℝ) : z x ∈ S := by simpa [z,S,Complex.mul_im] using abs_pos.mp hη
  let K (p : ℂ × ℂ) := deformedShiftVarianceContourWeightedPrimitive u t p.1 p.2
  let Z (p : ℝ × ℝ) := (z p.1,z p.2)
  have hK : ContinuousOn K (S ×ˢ S) :=
    (differentiableOn_deformedShiftVarianceContourWeightedPrimitive hn₀ u ht).continuousOn
  have hZC : Continuous Z := (hZ.comp continuous_fst).prodMk (hZ.comp continuous_snd)
  have hMap : MapsTo Z (Icc a b ×ˢ Icc a b) (S ×ˢ S) := fun p _ => ⟨hZn p.1,hZn p.2⟩
  have hP : ContinuousOn (uncurry P) (Icc a b ×ˢ Icc a b) := by
    change ContinuousOn (K ∘ Z) (Icc a b ×ˢ Icc a b)
    exact hK.comp hZC.continuousOn hMap
  change ‖∫ y in Icc a b, ∫ x in Icc a b, f x*g y*P x y‖ ≤ M*(6*C)*(∫ y in Icc a b, ‖g y‖)
  apply norm_deformedShiftVarianceContourHorizontalIntegral_le_of_envelope
    (K:=P) ht hM hC.le hf hg hP hF
  intro x hx y hy
  have hy' := hKernel (hWindow hx) (hWindow hy) hη hH (rfl : |η|=|η|) (rfl : |η|=|η|)
  exact deformedShiftVarianceContourHorizontal_same_sign_pointwise_le ht hC.le
    (hy'.1 rfl) hy'.2.2

end LevyProbe
