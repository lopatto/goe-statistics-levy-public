module

public import Gaussian.DeformedShiftNativeStability
public import Gaussian.DeformedShiftDenominatorApproximation
import Gaussian.ShiftExpectationBounds

/-! Two-sided free-convolution density and its transfer to the expected cavity Ward trace. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- The physical free branch has the original finite-diagonal density
bounds throughout both reflected bulk corridors. -/
theorem eventually_deformedShift_native_density {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      0 < t ∧ ∀ z : ℂ, z.re ∈ Icc (E₀-r/2) (E₀+r/2) → 0 < |z.im| → |z.im| ≤ H →
        1/A ≤ |(deformedFreeStieltjesComplex u t z).im| ∧
        |(deformedFreeStieltjesComplex u t z).im| ≤ A := by
  intro H
  obtain ⟨n₀,hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨n₀,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  obtain ⟨ht,_,hCorr⟩ := hCorr n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  refine ⟨ht,?_⟩
  intro z hE hz hH
  have hUpper (y : ℝ) (hy : 0 < y) (hyH : y ≤ H) :
      1/A ≤ |(freeStieltjes u t z.re y).im| ∧ |(freeStieltjes u t z.re y).im| ≤ A := by
    have h := hCorr z.re y ⟨hE,hy,hy.le,hyH⟩
    rw [abs_of_nonneg ((by positivity : 0 ≤ 1/A).trans h.1)]
    exact ⟨h.1,h.2.1⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hz) with h | h
  · rw [deformedFreeStieltjesComplex_of_im_neg u t h,Complex.conj_im,abs_neg]
    exact hUpper (-z.im) (neg_pos.mpr h) (by simpa only [abs_of_neg h] using hH)
  · rw [deformedFreeStieltjesComplex_of_im_nonneg u t h.le]
    exact hUpper z.im h (by simpa only [abs_of_pos h] using hH)

/-- A true cavity resolvent's absolute imaginary normalized trace is
integrable under the actual deterministic-start Gaussian law. -/
theorem integrable_abs_im_normalizedMinorResolventTrace {n : ℕ}
    (u : UpperEntries n) (i : Fin n) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun w => |(normalizedMinorResolventTrace w i z.re z.im).im|) (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hm := measurable_normalizedMinorResolventTrace i z.re hz
  exact (integrable_const (|z.im|⁻¹)).mono' (continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp hm)).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (Complex.abs_im_le_norm _).trans
        (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz))

/-- The good-event minor trace approximation controls its expected Ward
density, with the entire exceptional event charged at inverse height. -/
theorem integral_abs_im_normalizedMinorResolventTrace_le_of_good
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ A)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    (∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂gaussianFrom u t) ≤
      A+K/((n : ℝ)*|z.im|)+|z.im|⁻¹*(gaussianFrom u t).real Gᶜ := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hMeas : Measurable (fun w => |(normalizedMinorResolventTrace w i z.re z.im).im|) :=
    continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp
      (measurable_normalizedMinorResolventTrace i z.re hz))
  apply integral_le_of_nonneg_of_good_event (μ := μ) hMeas (fun w => abs_nonneg _) hG (by positivity)
  · intro w hw
    let z₁ := normalizedMinorResolventTrace w i z.re z.im
    let z₂ := deformedFreeStieltjesComplex u t z
    calc
      |z₁.im| = |z₂.im+(z₁-z₂).im| := by rw [Complex.sub_im]; congr 1; ring
      _ ≤ |z₂.im|+|(z₁-z₂).im| := abs_add_le _ _
      _ ≤ _ := add_le_add hFree ((Complex.abs_im_le_norm _).trans (hLocal w hw))
  · intro w
    exact (Complex.abs_im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)

end LevyProbe
