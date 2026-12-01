module

public import Gaussian.LSYOriginalEndpointMovingRatio
public import Gaussian.LSYPaddedFactorialPower

/-! Remove the exact padding error and the additive GOE elapsed time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- Pairwise endpoint convergence for the actual normalized padded laws
implies comparison of the native observable with stationary GOE. The
LSY v4 exceptional-set and position powers suffice for every fixed order. -/
theorem tendsto_lsy_native_endpoint_of_padded_tests
    (goeCompact : GOECompactBound) (μ : ∀ n, Measure (UpperEntries (n+1)))
    (νX νY : ∀ n, Measure (UpperEntries (2*n+1))) (E e h : ℕ → ℝ)
    {k : ℕ} (hk : 0 < k) {F : (Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {B : ℝ} {L : ℝ≥0} {ω₁ q D : ℝ} (hω₁ : ω₁ < 1) (hq : q*(k:ℝ) < 99) (hD : (k:ℝ) < D)
    (hClock : ∀ᶠ n in atTop, 0 ≤ h n ∧ h n ≤ 2*((n+1:ℕ):ℝ)^(ω₁-1)) :
    let rho := semicircleDensity 0
    (∀ᶠ n in atTop,
      let N := ((n+1:ℕ):ℝ)
      let error := 3^k*(L:ℝ)*(2*rho)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
      ‖factorialTest (μ n) (E n) rho F-factorialTest (νX n) (e n) rho F‖ ≤ error ∧
      ‖factorialTest (gaussianMixture (goe (n+1)) (h n)) 0 rho F-factorialTest (νY n) 0 rho F‖ ≤ error) →
    Tendsto (fun n => factorialTest (νX n) (e n) rho F-factorialTest (νY n) 0 rho F) atTop (𝓝 0) →
    Tendsto (fun n => factorialTest (μ n) (E n) rho F-factorialTest (goe (n+1)) 0 rho F) atTop (𝓝 0) := by
  intro rho hCompare hPadded
  let x (n : ℕ) := factorialTest (μ n) (E n) rho F
  let x' (n : ℕ) := factorialTest (νX n) (e n) rho F
  let y (n : ℕ) := factorialTest (gaussianMixture (goe (n+1)) (h n)) 0 rho F
  let y' (n : ℕ) := factorialTest (νY n) 0 rho F
  let z (n : ℕ) := factorialTest (goe (n+1)) 0 rho F
  have ha := tendsto_lsy_padded_factorial_power_majorant (k:=k) 3 (L:ℝ) (2*rho) B 2 hq hD
  have hX : Tendsto (fun n => x n-x' n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hCompare.mono fun _ H => H.1) ha
  have hY : Tendsto (fun n => y n-y' n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hCompare.mono fun _ H => H.2) ha
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hRight : Tendsto (fun n : ℕ => 2*((n+1:ℕ):ℝ)^(ω₁-1)) atTop (𝓝 0) := by
    have hPow : 0 < 1-ω₁ := sub_pos.mpr hω₁
    have he : -(1-ω₁) = ω₁-1 := by ring
    simpa only [Function.comp_def,he,mul_zero] using
      ((tendsto_rpow_neg_atTop hPow).comp hNlim).const_mul 2
  have hh : Tendsto h atTop (𝓝 0) :=
    squeeze_zero' (hClock.mono fun _ H => H.1) (hClock.mono fun _ H => H.2) hRight
  let time (n : ℕ) := h (n-1)
  have hTime : Tendsto time atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp (by
    simpa only [time,Nat.add_sub_cancel] using hh)
  have hPos : ∀ᶠ n in atTop, 0 ≤ time n :=
    (tendsto_sub_atTop_nat 1).eventually (hClock.mono fun _ H => H.1)
  have hGOE := (tendsto_factorialTest_additive_goe_sub_goe goeCompact time hTime hPos hk hF hFc).comp
    (tendsto_add_atTop_nat 1)
  have hZ : Tendsto (fun n => y n-z n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,time,Nat.add_sub_cancel,y,z,rho] using hGOE
  have hSum := ((hX.add hPadded).sub hY).add hZ
  simp only [add_zero,sub_zero] at hSum
  apply hSum.congr
  intro n
  change (x n-x' n+(x' n-y' n)-(y n-y' n))+(y n-z n) = x n-z n
  ring

end LevyProbe
