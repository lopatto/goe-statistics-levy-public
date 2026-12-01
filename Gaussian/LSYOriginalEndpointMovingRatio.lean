module

public import Gaussian.LSYEndpointSplice

/-! The final affine unfolding works with the exact selected startup clock. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The original fixed energy follows from the normalized fixed-energy
comparison whenever the actual density ratio and microscopic displacement
satisfy the stated bounds. The earlier variance time may depend on the
deterministic input sequence. -/
theorem lsy_original_endpoint_of_moving_density_ratio
    (goeCompact : GOECompactBound) (u : ∀ n, UpperEntries n)
    (t γ b reference target : ℕ → ℝ) {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e)
    (hRate : ∀ᶠ n in atTop, 0 < reference n ∧ 0 < target n ∧
      |target n/reference n-1| ≤ C*(n:ℝ)^(-e) ∧ |(n:ℝ)*target n*γ n| ≤ C)
    (hNative : ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n =>
        let a := reference n/semicircleDensity 0
        factorialTest (gaussianFrom (a • centeredDiagonalEntries (b n) (u n)) (a^2*t n))
          (a*(γ n-b n)) (semicircleDensity 0) F-factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < target n) ∧
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n => factorialTest (gaussianFrom (u n) (t n)) 0 (target n) F-
        factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  let ρ₀ := semicircleDensity 0
  have hρ₀ : 0 < ρ₀ := by unfold ρ₀; rw [semicircleDensity_zero]; positivity
  let a (n : ℕ) := reference n/ρ₀
  let q (n : ℕ) := target n/reference n
  let d (n : ℕ) := (n:ℝ)*target n*γ n
  let μ (n : ℕ) := gaussianFrom (a n • centeredDiagonalEntries (b n) (u n)) (a n^2*t n)
  let E (n : ℕ) := a n*(γ n-b n)
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := gaussianFrom_probability _ _
  refine ⟨hRate.mono fun n hn => hn.2.1,?_⟩
  intro k hk F hF hFc
  have hErr : Tendsto (fun n : ℕ => C*(n:ℝ)^(-e)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul C
  have hq : Tendsto q atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hRate,hErr.eventually_lt_const hε] with n hn hSmall
    simpa only [q,Real.dist_eq] using hn.2.2.1.trans_lt hSmall
  have hLimit := tendsto_factorialTest_of_moving_affine_test hk goeCompact μ E (fun _ => ρ₀)
    q d hq hC (hRate.mono fun n hn => hn.2.2.2) (hNative k hk) hF hFc
  obtain ⟨B,hB⟩ := hFc.exists_bound_of_continuous hF.continuous
  apply hLimit.congr'
  filter_upwards [hRate] with n hn
  have ha : 0 < a n := div_pos hn.1 hρ₀
  have hScale : a n*ρ₀ = reference n := div_mul_cancel₀ _ hρ₀.ne'
  have hEq := factorialTest_lsy_affine_centered_endpoint (u n) ha (t n) (b n) (γ n) 0
    (target n) hρ₀ hF.continuous.measurable hB
  rw [hScale,sub_zero] at hEq
  rw [hEq]

end LevyProbe
