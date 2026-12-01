module

public import Gaussian.LSYPaddedEndpointLimits
public import Gaussian.DysonPaddedDilation

/-! Return from the chosen Appendix C carrier to the original fixed-energy limit.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- The same normalized padded laws for all compact smooth tests suffice
for the original fixed energy, given the paired finite padding errors and
the moving density and classical-location rates.
The intermediate dimension has the exact value \(2N-1\). -/
theorem lsy_original_endpoint_of_padded_comparison
    (goeCompact : GOECompactBound) (u : ∀ n, UpperEntries n)
    (t γ b reference : ℕ → ℝ) (h : ℕ → ℝ)
    (νX νY : ∀ n, Measure (UpperEntries (2*n+1)))
    {C e ω₁ : ℝ} (hC : 0 ≤ C) (he : 0 < e) (hω₁ : ω₁ < 1)
    (hRate : ∀ᶠ n in atTop, let target := freeDensity (u n) (t n) 0
      0 < reference n ∧ 0 < target ∧ |target/reference n-1| ≤ C*(n:ℝ)^(-e) ∧
      |(n:ℝ)*target*γ n| ≤ C)
    (hClock : ∀ᶠ n in atTop, 0 ≤ h n ∧ h n ≤ 2*((n+1:ℕ):ℝ)^(ω₁-1)) :
    let rho := semicircleDensity 0
    let μ (n : ℕ) := gaussianFrom ((reference (n+1)/rho) • centeredDiagonalEntries (b (n+1)) (u (n+1)))
      ((reference (n+1)/rho)^2*t (n+1))
    let E (n : ℕ) := (reference (n+1)/rho)*(γ (n+1)-b (n+1))
    let ePad (n : ℕ) := dysonPaddedEnergyScale n*E n
    (∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∃ (q D B : ℝ) (L : ℝ≥0), q*(k:ℝ) < 99 ∧ (k:ℝ) < D ∧
      ∀ᶠ n in atTop,
        let N := ((n+1:ℕ):ℝ)
        let error := 3^k*(L:ℝ)*(2*rho)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
        ‖factorialTest (μ n) (E n) rho F-factorialTest (νX n) (ePad n) rho F‖ ≤ error ∧
        ‖factorialTest (gaussianMixture (goe (n+1)) (h n)) 0 rho F-factorialTest (νY n) 0 rho F‖ ≤ error) →
    (∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n => factorialTest (νX n) (ePad n) rho F-factorialTest (νY n) 0 rho F) atTop (𝓝 0)) →
    (∀ᶠ n in atTop, 0 < freeDensity (u n) (t n) 0) ∧
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n => factorialTest (gaussianFrom (u n) (t n)) 0 (freeDensity (u n) (t n) 0) F-
        factorialTest (goe n) 0 rho F) atTop (𝓝 0) := by
  intro rho μ E ePad hNative hPadded
  apply lsy_original_endpoint_of_moving_density_ratio goeCompact u t γ b reference
    (fun n => freeDensity (u n) (t n) 0) hC he hRate
  intro k hk F hF hFc
  obtain ⟨q,D,B,L,hq,hD,hCompare⟩ := hNative k hk F hF hFc
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_lsy_native_endpoint_of_padded_tests goeCompact μ νX νY E ePad h hk hF hFc hω₁ hq hD
    hClock hCompare (hPadded k hk F hF hFc)

end LevyProbe
