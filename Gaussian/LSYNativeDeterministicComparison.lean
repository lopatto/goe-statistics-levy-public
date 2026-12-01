module

public import Gaussian.LSYPaddedOriginalComparisonReduction
public import Gaussian.GOEDecimationCompact

/-! Native fixed-energy comparison suffices on the exact Appendix C carrier. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- The native observation form of the original centered comparison. -/
def LSYNativeDeterministicComparison (d A ω₁ : ℝ) : Prop :=
  ∀ (x : ∀ n, UpperEntries (n+1)) (G g s time E : ℕ → ℝ) (i : ∀ n, Fin (n+1)),
    LSYDeterministicComparisonData d A ω₁ x G g s time E i →
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    Tendsto (fun n =>
      factorialTest (gaussianFrom (x n) (s n+time n)) (E n) (semicircleDensity 0) F-
      factorialTest (goe (n+1)) 0 (semicircleDensity 0) F) atTop (𝓝 0)

/-- The native comparison extends to the nominal padded laws with the
same deterministic centers and the exact finite padding error. -/
theorem lsy_paddedDeterministicComparison_of_native
    {d A ω₀ ω₁ : ℝ} (hd : 0 < d) (hA : 1 < A)
    (hω₀ : ω₀ ≤ 1) (hω₁ : 0 < ω₁) (hω₁₀ : ω₁ < ω₀/3)
    (hNative : LSYNativeDeterministicComparison d A ω₁) :
    LSYPaddedDeterministicComparison d A ω₁ := by
  intro x G g s time E i hData ν k hk F hF hFc
  have hN := hNative x G g s time E i hData k hk F hF hFc
  obtain ⟨S,B,hS,hB,L,hTest,hSupport,hLip⟩ :=
    exists_compactSmoothFactorialTest_bounds (hF.of_le (by simp)) hFc
  let q := min d (min (ω₀/2) (1/((k:ℝ)+1)))
  have hq : 0 < q := lt_min hd (lt_min (by linarith only [hω₁,hω₁₀]) (by positivity))
  have hqδ : q ≤ d := min_le_left _ _
  have hq₀ : q ≤ ω₀/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqK : q*(k:ℝ) < 99 := by
    have hqK' := (min_le_right d _).trans (min_le_right (ω₀/2) (1/((k:ℝ)+1)))
    refine (mul_le_mul_of_nonneg_right hqK' (Nat.cast_nonneg k)).trans_lt ?_
    rw [one_div_mul_eq_div]
    have hk₁ : 0 < (k:ℝ)+1 := by positivity
    exact (div_lt_iff₀ hk₁).mpr (by nlinarith only [Nat.cast_nonneg (α:=ℝ) k])
  let D := (k:ℝ)+1
  have hD : (k:ℝ) < D := lt_add_one _
  let ρ := semicircleDensity 0
  let U (n : ℕ) := factorialTest (gaussianFrom (x n) (s n+time n)) (E n) ρ F
  let Up (n : ℕ) := factorialTest (ν n true) (dysonPaddedEnergyScale n*E n) ρ F
  let Y (n : ℕ) := factorialTest (gaussianMixture (goe (n+1)) (time n)) 0 ρ F
  let Yp (n : ℕ) := factorialTest (ν n false) 0 ρ F
  let Z (n : ℕ) := factorialTest (goe (n+1)) 0 ρ F
  let error (n : ℕ) :=
    let N := ((n+1:ℕ):ℝ)
    3^k*(L:ℝ)*(2*ρ)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
  have hCompare : ∀ᶠ n in atTop, ‖U n-Up n‖ ≤ error n ∧ ‖Y n-Yp n‖ ≤ error n := by
    have hTests := eventually_lsy_padded_deterministic_endpoint_tests (D:=D) hd hA hω₀ hω₁₀
      (half_pos hq) (half_lt_self hq) hqδ hq₀ (by dsimp only [D]; positivity) hLip hTest hSupport
    unfold LSYDeterministicComparisonData at hData
    filter_upwards [hData,hTests] with n hData hTests
    obtain ⟨hG,hg,hReg,hNorm,hDiag,hs,hsL,htU,ht₁,hh,hhU,hClock,_,_,hE,hNear,_⟩ := hData
    have hn : 1 ≤ (((n+1:ℕ):ℝ)) := by exact_mod_cast Nat.succ_pos n
    have hG₁ := hG.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hd.le))
    have hL := hsL.trans (le_add_of_nonneg_right hh.le)
    have h := hTests (x n) (G n) (g n) (s n) (s n+time n) (time n) hs ht₁ hG.1 hG₁ hg.1
      hReg hDiag hNorm rfl hh hhU hClock hL htU (i n) ⟨n/2,by omega⟩ (by rwa [hE])
    dsimp only at h
    rw [hE] at h
    exact h
  have hError : Tendsto error atTop (𝓝 0) :=
    tendsto_lsy_padded_factorial_power_majorant (k:=k) 3 (L:ℝ) (2*ρ) B 2 hqK hD
  have hU : Tendsto (fun n => U n-Up n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hCompare.mono fun _ h => h.1) hError
  have hY : Tendsto (fun n => Y n-Yp n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hCompare.mono fun _ h => h.2) hError
  have hClockPos : ∀ᶠ n in atTop, 0 ≤ time n := hData.mono fun _ h => h.2.2.2.2.2.2.2.2.2.1.le
  have hClockUpper : ∀ᶠ n in atTop, time n ≤ 2*((n+1:ℕ):ℝ)^(ω₁-1) :=
    hData.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1
  have hω₁₁ : ω₁ < 1 := by linarith only [hω₁₀,hω₀]
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hRight : Tendsto (fun n : ℕ => 2*((n+1:ℕ):ℝ)^(ω₁-1)) atTop (𝓝 0) := by
    have he : -(1-ω₁) = ω₁-1 := by ring
    simpa only [Function.comp_def,he,mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hω₁₁)).comp hNlim).const_mul 2
  have hTime : Tendsto time atTop (𝓝 0) := squeeze_zero' hClockPos hClockUpper hRight
  let time' (n : ℕ) := time (n-1)
  have hTime' : Tendsto time' atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp (by
    simpa only [time',Nat.add_sub_cancel] using hTime)
  have hClockPos' : ∀ᶠ n in atTop, 0 ≤ time' n := (tendsto_sub_atTop_nat 1).eventually hClockPos
  have hGOE : Tendsto (fun n => Y n-Z n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,time',Nat.add_sub_cancel,Y,Z,ρ] using
      (tendsto_factorialTest_additive_goe_sub_goe goeCompactBound_unconditional time'
        hTime' hClockPos' hk hF hFc).comp (tendsto_add_atTop_nat 1)
  have hSum := ((hN.sub hU).add hY).sub hGOE
  simp only [add_zero,sub_zero] at hSum
  apply hSum.congr
  intro n
  change ((U n-Z n)-(U n-Up n))+(Y n-Yp n)-(Y n-Z n) = Up n-Yp n
  ring

/-- The native LSY comparison implies the Gaussian-flow comparison
`GaussianFlowAtZero`. -/
theorem gaussianFlowAtZero_of_lsy_native_deterministic_comparison
    (hNative : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ω₀ ω₁ : ℝ,
      ω₀ ≤ 1 ∧ ω₀ ≤ 2*δ ∧ 0 < ω₁ ∧ ω₁ < ω₀/3 ∧ ω₁ < δ/8 ∧ ω₁ < 1/4 ∧
      ∀ A : ℝ, 1 < A → LSYNativeDeterministicComparison (δ/8) A ω₁) :
    GaussianFlowAtZero := by
  apply gaussianFlowAtZero_of_lsy_padded_deterministic_comparison goeCompactBound_unconditional
  intro δ hδ hδ₁
  obtain ⟨ω₀,ω₁,hω₀,hωδ,hω₁,hω₁₀,hω₁δ,hω₁₄,h⟩ := hNative δ hδ hδ₁
  refine ⟨ω₀,ω₁,hω₀,hωδ,hω₁,hω₁₀,hω₁δ,hω₁₄,fun A hA => ?_⟩
  exact lsy_paddedDeterministicComparison_of_native (div_pos hδ (by norm_num)) hA hω₀ hω₁ hω₁₀ (h A hA)

end LevyProbe
