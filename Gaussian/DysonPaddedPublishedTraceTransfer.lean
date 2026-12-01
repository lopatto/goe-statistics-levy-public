module

public import Gaussian.DysonPaddedActualTraceTransfer
public import Gaussian.DysonPaddedPublishedProbability
public import Gaussian.DysonPaddedNormalizedGapSplice
public import Gaussian.DysonPaddedTraceTrack

/-! The actual full endpoint trace survives padding on the original Brownian carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact selected track reads the same endpoint at its compressed physical time. -/
theorem DysonPaddedPairWindow.normalizedTraceTrack_at_physicalTime
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)}
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d) (p : Ω × DysonPaddedBrownianSamples n)
    (a : Icc (0:ℝ) 1) (t : Icc (0:ℝ) (T:ℝ)) :
    R.normalizedTraceTrack (fun _ => 0) p a.val (dysonPaddedEnergyScale n*t.val) =
      R.normalizedPath 0 a p (DysonPaddedPairWindow.normalizedTime n t) := by
  have ht := (DysonPaddedPairWindow.normalizedTime n t).property
  simp only [DysonPaddedPairWindow.normalizedTraceTrack,dite_eq_left a.property,mul_zero,add_zero]
  exact extendDysonWindowPath_of_mem _ _ ht

/-- The energy-rescaled padded trace differs from the native trace only on
the same exceptional event for the retained ranks and remote ghosts. -/
theorem measureReal_dysonPadded_normalized_trace_bad_le_of_native_and_ghost
    {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 5 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q 1 center outer gap d) :
    let N := ((n+1:ℕ):ℝ)
    (P.prod Q).real {p | ∃ (b : Bool) (t : Icc (0:ℝ) 1) (z : ℂ), |z.re| ≤ 1 ∧ N⁻¹ ≤ z.im ∧
        2*N^(-98:ℝ) <
          ‖stieltjesVector (R.normalizedPath 0 (dysonPaddedEndpointLabel b) p
              (DysonPaddedPairWindow.normalizedTime n t)) ((dysonPaddedEnergyScale n:ℂ)*z)-
            stieltjesVector (R.nativePath b p t) z‖} ≤
      (P.prod Q).real {p | ∃ b,
        (∃ t k, N^(-100:ℝ) < |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
        ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < N^(C+200)} := by
  intro N
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN := zero_lt_one.trans_le hN₁
  let radius := N^(C+200)/2
  have hBig : 2 ≤ N^(C+200) := hN₂.trans (by
    nth_rw 1 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC]))
  have hr : 0 < radius := div_pos (Real.rpow_pos_of_pos hN _) (by norm_num)
  have hGhostFactor : ((n:ℝ)/N)*radius⁻¹ ≤ N^(-98:ℝ) := by
    have hFrac : (n:ℝ)/N ≤ 1 := (div_le_one hN).2 (by dsimp only [N]; exact_mod_cast (Nat.le_succ n))
    calc
      _ ≤ radius⁻¹ := mul_le_of_le_one_left (inv_nonneg.2 hr.le) hFrac
      _ = 2*N^(-(C+200)) := by dsimp only [radius]; rw [inv_div,Real.rpow_neg hN.le,div_eq_mul_inv]
      _ ≤ N*N^(-(C+200)) := mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hN.le _)
      _ = N^(1-(C+200)) := by nth_rw 1 [← Real.rpow_one N]; rw [← Real.rpow_add hN,sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC])
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro p ⟨b,t,z,hE,hη,hbad⟩
  by_contra hNo
  obtain ⟨hNative,hGhost⟩ := not_or.mp (fun h => hNo ⟨b,h⟩)
  have hI : 0 < z.im := (inv_pos.mpr hN).trans_le hη
  have hPoint (k : Fin (n+1)) :
      |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k| ≤ N^(-100:ℝ) :=
    le_of_not_gt fun h => hNative ⟨t,k,h⟩
  have hFar (k : Fin n) : radius ≤ |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)-z.re| := by
    have hAbs : N^(C+200) ≤ |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| :=
      le_of_not_gt fun h => hGhost ⟨t,k,h⟩
    have hTriangle := abs_sub_le (R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)) z.re 0
    rw [sub_zero,sub_zero] at hTriangle
    dsimp only [radius]
    linarith only [hAbs,hTriangle,hE,hBig]
  have hNormalized : R.normalizedPath 0 (dysonPaddedEndpointLabel b) p
      (DysonPaddedPairWindow.normalizedTime n t) = dysonPaddedEnergyScale n • R.paddedEndpoint b p t := by
    funext i
    change _ = dysonPaddedEnergyScale n*(R.paddedEndpoint b p t i)
    simpa only [add_zero,DysonPaddedPairWindow.paddedEndpoint] using
      R.normalizedPath_apply_originalTime 0 (dysonPaddedEndpointLabel b) p t i
  have hBound := norm_stieltjesVector_dysonPaddedActual_sub_native_le (center b)
    (R.paddedEndpoint b p t) (R.nativePath b p t) z hI (Real.rpow_nonneg hN.le _) hr hPoint hFar
  have hTall : N^(-100:ℝ)/z.im^2 ≤ N^(-98:ℝ) := calc
    _ ≤ N^(-100:ℝ)/(N⁻¹)^2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (by positivity)
      (pow_le_pow_left₀ (inv_nonneg.2 hN.le) hη 2)
    _ = N^(-98:ℝ) := by
      rw [inv_pow,div_inv_eq_mul,← Real.rpow_two,← Real.rpow_add hN]
      norm_num
  rw [hNormalized] at hbad
  exact (not_lt_of_ge (hBound.trans ((add_le_add hTall hGhostFactor).trans_eq (by ring)))) hbad


set_option linter.unusedVariables false in
/-- The original large-ghost comparison gives the uniform physical trace
at every positive native height above the inverse dimension. -/
theorem eventually_measureReal_dysonPaddedPairWindow_normalized_trace_bad_le (C₀ D : ℝ) :
    let C := max (C₀+3) 5
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (s : ℝ) (hs : s ≤ 1)
      (center : Bool → Fin (n+1)),
      let N := ((n+1:ℕ):ℝ)
      let P := (gaussianFrom u s).prod (goe (n+1))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(C+200)) (N^5) dysonPaddedMatrixStarts,
      ‖u‖ ≤ N^C₀ →
      (P.prod Q).real {p | ∃ (b : Bool) (t : Icc (0:ℝ) 1) (z : ℂ), |z.re| ≤ 1 ∧ N⁻¹ ≤ z.im ∧
        2*N^(-98:ℝ) <
          ‖stieltjesVector (R.normalizedPath 0 (dysonPaddedEndpointLabel b) p
              (DysonPaddedPairWindow.normalizedTime n t)) ((dysonPaddedEnergyScale n:ℂ)*z)-
            stieltjesVector (R.nativePath b p t) z‖} ≤ N^(-D) := by
  intro C
  filter_upwards [eventually_measureReal_dysonPaddedPairWindow_original_native_or_ghost_bad_le C₀ D,
    eventually_ge_atTop (1:ℕ)] with n hApp hn
  intro u s hs center N P Q _ R hu
  exact (measureReal_dysonPadded_normalized_trace_bad_le_of_native_and_ghost hn (le_max_right _ _) R).trans
    (hApp u s hs center R hu)

end LevyProbe
