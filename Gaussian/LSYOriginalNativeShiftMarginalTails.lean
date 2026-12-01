module

public import Gaussian.LSYPaddedNativeLabelShiftProbability

/-! The original raw Appendix C phases on their two native matrix laws.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A pointwise bound on a good set controls the tail of the real image law. -/
theorem measureReal_map_abs_gt_le_of_good {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {a b : ℝ} {good : Set Ω} (hMass : μ.real goodᶜ ≤ b)
    (hSmall : ∀ w ∈ good, |X w| ≤ a) :
    (μ.map X).real {x | a < |x|} ≤ b := by
  have hBad : MeasurableSet {x : ℝ | a < |x|} :=
    measurableSet_lt measurable_const measurable_id.abs
  rw [map_measureReal_apply hX hBad]
  apply (measureReal_mono ?_).trans hMass
  intro w hw
  exact fun hGood => (not_lt_of_ge (hSmall w hGood)) hw

/-- Both exact Appendix C shift laws have the requested arbitrary-power
tails in their original matrix dimension, before any carrier transfer. -/
theorem eventually_lsy_original_native_rawShift_marginal_tails
    {δ A ω₀ ω₁ q D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q)
    (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3) (hD : 0 ≤ D) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ : ℝ≥0 := (semicircleDensity 0).toNNReal
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      N^δ*g ≤ s → s ≤ N^(-δ)*G^2 → N^(ω₀-1) ≤ s →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), freeClassicalLocation u s i₀ = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^(εa/4)/κ)
      let ζx (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (freeClassicalLocation u s i))
      let ζz (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (lsyGOEClassicalLocation i))
      Measurable ζx ∧ Measurable ζz ∧
        ((gaussianFrom u s).map ζx).real {a | N^(q/2) < |a|} ≤ N^(-D) ∧
        ((goe (n+1)).map ζz).real {a | N^(q/2) < |a|} ≤ N^(-D) := by
  intro εa ωℓ
  let ρ := (semicircleDensity 0).toNNReal
  let β := q/2
  let ε := εa/4
  let ξ := min β ω₁/2
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  have hβ : 0 < β := half_pos hq
  have hGap : ω₁ < ω₀/2 := by linarith only [hSep,hω₁]
  have hεa : 0 < εa := lt_min (by positivity) (div_pos (sub_pos.mpr hGap) (by norm_num))
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hJump : ω₁ < ωℓ := by dsimp only [ωℓ]; linarith
  have hRθ : ω₁+ε < ω₀/2 := by
    have h := min_le_right (ω₁/120) ((ω₀/2-ω₁)/64)
    have hεa' : εa ≤ (ω₀/2-ω₁)/64 := h
    dsimp only [ε]
    linarith
  have hξ : 0 < ξ := half_pos (lt_min hβ hω₁)
  have hξβ : ξ < β := by dsimp only [ξ]; linarith only [min_le_left β ω₁,hβ]
  have hξω : ξ < ω₁ := by dsimp only [ξ]; linarith only [min_le_right β ω₁,hω₁]
  have hK : 0 ≤ (2:ℝ)^(ω₁+ε)/(ρ:ℝ) := by positivity
  obtain ⟨C,hC,hGrid⟩ := exists_eventually_lsy_initial_primitive_rank_grids
    hδ hA hξ (hξω.trans hGap) hω₀ hGap hD
  have hAmp := (tendsto_add_atTop_nat 1).eventually
    (eventually_lsy_native_cutoff_shift_amplitude_of_grid hρ hξ hξβ hξω (hξω.trans hGap)
      hRθ hK hC.le)
  have hClock := eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hJump hε
  filter_upwards [eventually_ge_atTop (1:ℕ),hGrid,hAmp,hClock]
    with n hn hGrid hAmp hClock
  intro u G g s N M κ ρ₀ hG hGδ hg hReg hsLo hsHi hsω₀ hDiag i₀ hi₀ hDensity t₁ time cutoff f ζx ζz
  have hN₁ : 1 < N := by change (1:ℝ) < ((n+1:ℕ):ℝ); exact_mod_cast (by omega : 1 < n+1)
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hG₁ : G < 1 := hGδ.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hN₁ (neg_lt_zero.mpr hδ))
  have hs : 0 < s := (Real.rpow_pos_of_pos hN _).trans_le hsω₀
  obtain ⟨lo,hi,good,hGood⟩ := hGrid u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hDensity
  let R := (t₁*M^ε/κ)/(ρ:ℝ)
  obtain ⟨ht,hCut,hR,hRHi,_,_,_,hEq⟩ := hClock
  have hProfile : f = cutoffShiftPrimitive (scaledShiftCutoff R)
      (truncatedCauchyLebesgueDensity time ρ cutoff) := hEq
  have htPos : 0 < time := (Real.rpow_pos_of_pos hN _).trans_le ht
  have hF : Continuous f := continuous_goeShiftRawHeatProfileTest htPos hρ (htPos.trans_le hCut) _
  have hRank (i : Fin (n+1)) : Continuous (fun w => ascendingGOEEigenvalue w i) :=
    (continuous_apply i).comp (continuous_ascendingGOEEigenvalues (n+1))
  have hX : Measurable ζx :=
    (continuous_finsetSum _ fun i _ => (hF.comp (hRank i)).sub continuous_const).measurable
  have hZ : Measurable ζz :=
    (continuous_finsetSum _ fun i _ => (hF.comp (hRank i)).sub continuous_const).measurable
  have hPow : N^β/2 ≤ N^(q/2) := by
    change N^β/2 ≤ N^β
    exact half_le_self (Real.rpow_nonneg hN.le _)
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability _ _
  refine ⟨hX,hZ,?_,?_⟩
  · apply measureReal_map_abs_gt_le_of_good (gaussianFrom u s) hX (hGood true).2.2.2.1
    intro w hw
    apply le_trans ?_ hPow
    have h := hAmp i₀ (lo true) (hi true) (hGood true).1 (hGood true).2.1 time cutoff ht hCut
      R hR hRHi (ascendingGOEEigenvalue w) (freeClassicalLocation u s)
      (ascendingGOEEigenvalue_mono _) (monotone_freeClassicalLocation_positive_time u hs)
      (by simpa [hρ'] using (hGood true).2.2.2.2 w hw)
    simpa only [ζx,hProfile] using h
  · apply measureReal_map_abs_gt_le_of_good (goe (n+1)) hZ (hGood false).2.2.2.1
    intro w hw
    apply le_trans ?_ hPow
    have h := hAmp (⟨n/2,by omega⟩ : Fin (n+1)) (lo false) (hi false)
      (hGood false).1 (hGood false).2.1 time cutoff ht hCut R hR hRHi
      (ascendingGOEEigenvalue w) lsyGOEClassicalLocation (ascendingGOEEigenvalue_mono _)
      (monotone_lsyGOEClassicalLocation (n+1))
      (by simpa [hρ'] using (hGood false).2.2.2.2 w hw)
    simpa only [ζz,hProfile] using h

end LevyProbe
