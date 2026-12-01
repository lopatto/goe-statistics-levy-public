module

public import Gaussian.InterpolationStableTraceWindow
import Gaussian.GOEConditioning

/-! The microscopic conditional Gaussian trace estimate for the mixed interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Once the physical reference estimates and the initial rank matching
hold, the actual Gaussian flow has the source-scale trace estimate under
arbitrary polynomial tails, at every positive variance time. -/
theorem eventually_gaussianFrom_traceResponse_interpolationReference_arbitraryPowerTail
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 2 ≤ A)
    (hε : 0 < ε) (hq : 0 ≤ q) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (D : UpperEntries n) (E₀ r s p : ℝ) (lo hi : Fin n) (path : ℝ → ℝ) (b L B U c : ℝ),
        0 ≤ p → p ≤ 1 → lo < hi → Measurable path →
        (∀ i j, i ≠ j → symmetricFill D i j = 0) →
        0 < r → r ≤ 1 → 0 < s → s ≤ H^2/2 → 0 ≤ L → 0 ≤ b → 0 ≤ U → 0 < c →
        (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|) →
        (∀ i ∈ Icc lo hi, |symmetricFill D i i-path i| ≤ b) →
        b+L ≤ (n : ℝ)^(4*δ-1)/2 → s*B ≤ 1/4 → 4*(b+L)*U/(n : ℝ)^(4*δ-1) ≤ c/8 →
        1/A ≤ c/2 → U+c/2 ≤ A → 4*(b+L)*U ≤ (n : ℝ)^ε/(n : ℝ) →
        let d := fun i => symmetricFill D i i
        let μ := interpolationReferenceMeasure p lo hi path d
        (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          c ≤ (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im) →
        (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt s →
          (spectralMeasureStieltjes μ z).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ B) →
        (gaussianFrom D s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
          ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
            W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-
              freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤
          (n : ℝ)^(-q) := by
  intro H
  obtain ⟨W,hW,hLaw⟩ := eventually_gaussianFrom_traceResponse_arbitraryPowerTail_on_stableWindow
    hδ hδ₄ ((by norm_num : (1 : ℝ) < 2).trans_le hA) hε hq
  refine ⟨W+1,by positivity,?_⟩
  filter_upwards [hLaw] with n hNative
  intro D E₀ r s p lo hi path b L B U c hp₀ hp₁ h hPath hDiag hr hr₁ hs hTime hL hb hU hc
    hLip hRanks hWidth hSmall hError hLow hUp hMagnitude d μ hLower hBounds
  obtain ⟨hWindow,hCompare⟩ := stableGaussianTraceWindow_of_interpolationReference hA hp₀ hp₁ h hPath D
    hDiag hr hr₁ hs hTime hL hb hU hc hLip hRanks hWidth hSmall hError hLow hUp hLower hBounds
  let _ : IsProbabilityMeasure (gaussianFrom D s) := gaussianFrom_probability D s
  refine (measureReal_mono ?_).trans (hNative D E₀ r s hWindow)
  rintro y ⟨E,hE,η,hη,hFail⟩
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hPos : 0 < η := (Real.rpow_pos_of_pos hN _).trans_le hη.1
  have hD := (hCompare E hE η hη).trans (div_le_div_of_nonneg_right hMagnitude hPos.le)
  let m := freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)
  let f := freeStieltjes D s E η
  let g := traceResolvent y E η
  have hg : g-m = (g-f)+(f-m) := by ring
  have hTri : ‖g-m‖ ≤ ‖g-f‖+‖f-m‖ := by rw [hg]; exact norm_add_le _ _
  refine ⟨E,hE,η,hη,?_⟩
  change W*(n : ℝ)^ε/((n : ℝ)*η) < ‖g-f‖
  have hA : (W+1)*(n : ℝ)^ε/((n : ℝ)*η) =
      W*(n : ℝ)^ε/((n : ℝ)*η)+((n : ℝ)^ε/(n : ℝ))/η := by ring
  change (W+1)*(n : ℝ)^ε/((n : ℝ)*η) < ‖g-m‖ at hFail
  change ‖f-m‖ ≤ ((n : ℝ)^ε/(n : ℝ))/η at hD
  rw [hA] at hFail
  linarith only [hFail,hD,hTri]

end LevyProbe
