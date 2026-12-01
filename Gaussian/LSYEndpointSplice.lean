module

public import Gaussian.LSYEndpointUnfolding
public import Gaussian.LSYEndpointDensityRatio
public import Gaussian.FactorialTestMovingAffine

/-! The normalized endpoint comparison implies the physical fixed-energy comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- `universalityperturbation2`: the additive GOE short-time endpoint and
stationary GOE have the same fixed-energy limiting factorial tests when
the added variance tends to zero. -/
theorem tendsto_factorialTest_additive_goe_sub_goe (goeCompact : GOECompactBound)
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ᶠ n in atTop, 0 ≤ s n)
    {k : ℕ} (hk : 0 < k) {F : (Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => factorialTest (gaussianMixture (goe n) (s n)) 0 (semicircleDensity 0) F-
      factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  let ρ := semicircleDensity 0
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [semicircleDensity_zero]; positivity
  let q (n : ℕ) := dysonOUScale (s n)
  have hq : Tendsto q atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hs
    simp only [add_zero] at h
    have hSqrt := (Real.continuous_sqrt.tendsto (1:ℝ)).comp h
    change Tendsto (fun n => Real.sqrt (1+s n)) atTop (𝓝 (Real.sqrt 1)) at hSqrt
    rw [Real.sqrt_one] at hSqrt
    exact hSqrt
  have h := tendsto_factorialTest_of_moving_affine_test hk goeCompact goe
    (fun _ => 0) (fun _ => ρ) q (fun _ => 0) hq (M := 0) le_rfl
    (Eventually.of_forall fun _ => by simp) (fun T _ _ => by simp [ρ]) hF hFc
  obtain ⟨B,hB⟩ := hFc.exists_bound_of_continuous hF.continuous
  apply h.congr'
  filter_upwards [hs₀] with n hn
  rw [factorialTest_additive_goe_eq_scaled hn 0 ρ hF.continuous.measurable hB,zero_div,
    factorialTest_eq_affine_unfolded_test (goe n) 0 0 (ρ*q n) hρ.ne' hF.continuous.measurable hB]
  simp only [sub_self,mul_zero,add_zero,mul_div_cancel_left₀ _ hρ.ne']

/-- `universalityperturbation2`: the correctly rescaled LSY short-time
variance is small enough to pass from the additive GOE endpoint to GOE. -/
theorem tendsto_factorialTest_lsy_short_additive_goe_sub_goe (goeCompact : GOECompactBound)
    (a : ℕ → ℝ) {A ω₁ : ℝ} (hω₁ : ω₁ < 1)
    (hScale : ∀ᶠ n in atTop, |a n| ≤ A)
    {k : ℕ} (hk : 0 < k) {F : (Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => factorialTest (gaussianMixture (goe n) ((a n)^2*(n : ℝ)^(ω₁-1)))
      0 (semicircleDensity 0) F-factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  let s (n : ℕ) := (a n)^2*(n : ℝ)^(ω₁-1)
  have hs₀ (n : ℕ) : 0 ≤ s n := by dsimp only [s]; positivity
  have hClock : Tendsto (fun n : ℕ => A^2*(n : ℝ)^(ω₁-1)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hω₁)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul (A^2)
    simpa only [Function.comp_apply,neg_sub,mul_zero] using h
  have hs : Tendsto s atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hScale,hClock.eventually_lt_const hε] with n hn hClock_n
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hs₀ n)]
    have hSquare : (a n)^2 ≤ A^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    exact (mul_le_mul_of_nonneg_right hSquare (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt hClock_n
  exact tendsto_factorialTest_additive_goe_sub_goe goeCompact s hs (Eventually.of_forall hs₀) hk hF hFc

/-- `universalityperturbation2`: starting with the normalized LSY
comparison at the chosen classical label, transport it to the original
fixed energy. The original scale bounds imply density-ratio convergence
and bound the possibly oscillating microscopic translation. -/
theorem lsy_original_endpoint_of_normalized_comparison
    (goeCompact : GOECompactBound) (u : ∀ n, UpperEntries n) (r g t γ b : ℕ → ℝ)
    {δ A ω₀ ω₁ Q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hω₀δ : ω₀ ≤ 2*δ)
    (hω₁ : 0 < ω₁) (hω₁₀ : ω₁ < ω₀/3) (hQ : 0 ≤ Q)
    (hWindow : ∀ᶠ n in atTop,
      0 < r n ∧ r n ≤ 1 ∧ (n : ℝ)^(δ-1) ≤ g n ∧ RegularAt (u n) 0 (r n) (g n) 10 A ∧
        (n : ℝ)^δ*g n ≤ t n ∧ t n ≤ (n : ℝ)^(-δ)*(r n)^2 ∧
        (∀ i j, i ≠ j → symmetricFill (u n) i j = 0))
    (hRanks : ∀ᶠ n in atTop, ∃ i : Fin n,
      γ n = freeClassicalLocation (u n) (t n) i ∧
      b n = freeClassicalLocation (u n) (t n-(n : ℝ)^(ω₁-1)) i ∧ |γ n| ≤ Q/n)
    (hNative : ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n =>
        let a := freeDensity (u n) (t n-(n : ℝ)^(ω₁-1)) (b n)/semicircleDensity 0
        factorialTest (gaussianFrom (a • centeredDiagonalEntries (b n) (u n)) (a^2*t n))
          (a*(γ n-b n)) (semicircleDensity 0) F-factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < freeDensity (u n) (t n) 0) ∧
      ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
        Tendsto (fun n => factorialTest (gaussianFrom (u n) (t n)) 0 (freeDensity (u n) (t n) 0) F-
          factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  let ρ₀ := semicircleDensity 0
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; rw [semicircleDensity_zero]; positivity
  let ref (n : ℕ) := freeDensity (u n) (t n-(n : ℝ)^(ω₁-1)) (b n)
  let target (n : ℕ) := freeDensity (u n) (t n) 0
  let a (n : ℕ) := ref n/ρ₀
  let q (n : ℕ) := target n/ref n
  let d (n : ℕ) := (n : ℝ)*target n*γ n
  let μ (n : ℕ) := gaussianFrom (a n • centeredDiagonalEntries (b n) (u n)) ((a n)^2*t n)
  let E (n : ℕ) := a n*(γ n-b n)
  let e := (ω₀-ω₁)/2
  have he : 0 < e := by dsimp only [e]; linarith only [hω₁,hω₁₀]
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := gaussianFrom_probability _ _
  obtain ⟨C,hC,hBound⟩ := exists_eventually_lsy_endpoint_density_ratio_and_shift hδ hA hω₀δ hω₁ hω₁₀ hQ
  have hRates : ∀ᶠ n in atTop, 0 < ref n ∧ 0 < target n ∧ |q n-1| ≤ C*(n : ℝ)^(-e) ∧ |d n| ≤ C := by
    filter_upwards [hBound,hWindow,hRanks] with n hn hw hR
    obtain ⟨hr,hr₁,hg,hReg,htLo,htHi,hDiag⟩ := hw
    obtain ⟨i,hγ,hb,hNear⟩ := hR
    have h := hn (u n) (r n) (g n) (t n) hr hr₁ hg hReg htLo htHi hDiag i
      (by rwa [← hγ])
    have heq : -e = -(ω₀-ω₁)/2 := by dsimp only [e]; ring
    simpa only [ref,target,q,d,hγ,hb,heq] using h
  refine ⟨hRates.mono fun n hn => hn.2.1,?_⟩
  intro k hk F hF hFc
  have hPow : Tendsto (fun n : ℕ => C*(n : ℝ)^(-e)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul C
  have hq : Tendsto q atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hRates,hPow.eventually_lt_const hε] with n hn heₙ
    simpa only [Real.dist_eq] using hn.2.2.1.trans_lt heₙ
  have hLimit := tendsto_factorialTest_of_moving_affine_test hk goeCompact μ E (fun _ => ρ₀)
    q d hq hC.le (hRates.mono fun n hn => hn.2.2.2) (hNative k hk) hF hFc
  obtain ⟨B,hB⟩ := hFc.exists_bound_of_continuous hF.continuous
  apply hLimit.congr'
  filter_upwards [hRates] with n hn
  have ha : 0 < a n := div_pos hn.1 hρ₀
  have hScale : a n*ρ₀ = ref n := div_mul_cancel₀ _ hρ₀.ne'
  have hEq := factorialTest_lsy_affine_centered_endpoint (u n) ha (t n) (b n) (γ n) 0 (target n)
    hρ₀ hF.continuous.measurable hB
  rw [hScale,sub_zero] at hEq
  rw [hEq]

end LevyProbe
