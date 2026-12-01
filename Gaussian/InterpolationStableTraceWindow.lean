module

public import Gaussian.InterpolationFiniteCharacteristics
public import Gaussian.SchurFluctuationAveragingNativeHighMoments

/-! The actual normalized interpolation reference supplies the Gaussian trace rectangle. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The source-scale deterministic reference controls the finite scalar
characteristic on every point of the stochastic Gaussian trace window. -/
theorem stableGaussianTraceWindow_of_interpolationReference
    {n : ℕ} {δ A p E₀ r s : ℝ} (hA : 2 ≤ A) {lo hi : Fin n}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (D : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill D i j = 0)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 0 < s) (hTime : s ≤ (1/(16*A^2))^2/2)
    {L b B U c : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hU : 0 ≤ U) (hc : 0 < c)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hRanks : ∀ i ∈ Icc lo hi, |symmetricFill D i i-path i| ≤ b)
    (hWidth : b+L ≤ (n : ℝ)^(4*δ-1)/2) (hSmall : s*B ≤ 1/4)
    (hError : 4*(b+L)*U/(n : ℝ)^(4*δ-1) ≤ c/8)
    (hLowConstant : 1/A ≤ c/2) (hUpConstant : U+c/2 ≤ A) :
    let d := fun i => symmetricFill D i i
    let μ := interpolationReferenceMeasure p lo hi path d
    let H := 1/(16*A^2)
    (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
      c ≤ (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im) →
    (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt s →
      (spectralMeasureStieltjes μ z).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ B) →
    StableGaussianTraceWindow δ A D E₀ r s ∧
      ∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
      ‖freeStieltjes D s E η-freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖ ≤
        4*(b+L)*U/η := by
  intro d μ H hLower hBounds
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hFloor : 0 < (n : ℝ)^(4*δ-1) := Real.rpow_pos_of_pos hN _
  have hA₀ : 0 < A := by linarith only [hA]
  have hSlope : min 1 ((1/A)/(A*(1+(4*A^2)^2))) ≤ (1/2 : ℝ) := by
    apply (min_le_right _ _).trans
    have hDen : 1 ≤ A*(1+(4*A^2)^2) := by
      have hP : 1 ≤ 1+(4*A^2)^2 := le_add_of_nonneg_right (sq_nonneg _)
      exact (by linarith only [hA] : 1 ≤ A).trans (le_mul_of_one_le_right hA₀.le hP)
    exact ((div_le_self (by positivity : 0 ≤ 1/A) hDen).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA))
  have hF (E : ℝ) (hE : E ∈ Icc (E₀-r/2) (E₀+r/2)) (η : ℝ)
      (hη : η ∈ Icc ((n : ℝ)^(4*δ-1)) H) :=
    interpolationFiniteCharacteristic_stable_of_reference hp₀ hp₁ h hPath D hDiag hL hb
      (hFloor.trans_le hη.1) hs hc hLip hRanks
      (hWidth.trans (div_le_div_of_nonneg_right hη.1 (by norm_num))) hSmall
      ((div_le_div_of_nonneg_left (by positivity) hFloor hη.1).trans hError)
      (hLower E hE η hη) (hBounds E hE)
  refine ⟨⟨hr,hr₁,hs,hTime,hDiag,?_⟩,?_⟩
  · intro E η hE hη
    obtain ⟨_,hLow,hUp,hMass,hStable⟩ := hF E hE η hη
    exact ⟨hLowConstant.trans hLow,hUp.trans hUpConstant,hMass,hSlope.trans hStable⟩
  · intro E hE η hη
    exact (hF E hE η hη).1

end LevyProbe
