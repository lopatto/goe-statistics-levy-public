module

public import Gaussian.LSYCanonicalGOEFourierBand
public import Gaussian.LSYPaddedNativeLabelShiftProbability
public import Gaussian.LSYGOEAlignedShiftSupport
public import Gaussian.LSYPaddedAlignedRankSupport
public import Gaussian.DysonPaddedNativeEndpointWindow
public import Gaussian.CommonRestrictedGoodEvent

/-! The exact shifted native endpoint can be observed in the canonical Fourier band.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators

namespace LevyProbe

/-- In the original comparison the translated native GOE endpoint has
the same supported tuples in the two observed label conventions. Their
expectations differ by an arbitrary-power tail on the original carrier.
The label cutoff and both starting phases are literally those of (7.16). -/
theorem eventually_norm_lsy_original_observed_integral_sub_canonical_band_le
    {δ A D ω₀ ω₁ q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hD : 0 ≤ D)
    (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    (hq : 0 < q) (hq₀ : q ≤ ω₀)
    {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : (Fin (k+1) → ℝ) → V} (hF : Continuous F) {B S : ℝ}
    (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (s : ℝ≥0),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let ρ := (semicircleDensity 0).toNNReal
      let Cghost := max (A+3) 5
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      N^δ*g ≤ (s:ℝ) → (s:ℝ) ≤ N^(-δ)*G^2 → N^(ω₀-1) ≤ (s:ℝ) →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ ix : Fin (n+1), freeClassicalLocation u (s:ℝ) ix = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let iy : Fin (n+1) := ⟨n/2,by omega⟩
      let center (b : Bool) := if b then ix else iy
      let P := (gaussianFrom u (s:ℝ)).prod (goe (n+1))
      let t₁ := M^(ω₁-1)
      let time := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest time ρ cutoff (t₁*M^(εa/4)/κ)
      let ζx (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (freeClassicalLocation u (s:ℝ) i))
      let ζy (w : UpperEntries (n+1)) := ∑ i : Fin (n+1),
        (f (ascendingGOEEigenvalue w i)-f (lsyGOEClassicalLocation i))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(Cghost+200)) (N^5) dysonPaddedMatrixStarts,
      ∀ t : Icc (0:ℝ) ((1:ℝ≥0):ℝ), κ*t.val = t₁ →
      let m := ⌊N^q⌋₊
      ∀ lo hi : Fin (n+1), (lo:ℝ) = (iy:ℝ)-(m:ℝ) → (hi:ℝ) = (iy:ℝ)+(m:ℝ) →
        let v (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n)
            (i : Fin (n+1)) :=
          N*(ρ:ℝ)*R.nativePath false w t i+ζx w.1.1-ζy w.1.2
        ‖(∫ w, ∑ j ∈ orderedFactorialBand (k+1) (Finset.Icc lo hi), F (fun i => v w (j i)) ∂(P.prod Q))-
          (∫ w, ∑ j ∈ goeCentralLabelTuples (n+1) k m, F (fun i => v w (j i)) ∂(P.prod Q))‖ ≤
          12*B*N^(((k+1:ℕ):ℝ)-D) := by
  intro εa ωℓ
  let β := q/4
  let ε := εa/4
  let ρ := (semicircleDensity 0).toNNReal
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  have hρ₀ : 0 < (ρ:ℝ) := hρ
  have hβ : 0 < β := by unfold β; positivity
  have hβq : β < q/2 := by unfold β; linarith only [hq]
  have hGap : ω₁ < ω₀/2 := by linarith only [hSep,hω₁]
  have hω₀₁ := hω₀.trans (min_le_left _ _)
  have hω₁₁ : ω₁ ≤ 1 := by linarith only [hGap,hω₀₁]
  have hεa : 0 < εa := lt_min (by positivity) (div_pos (sub_pos.mpr hGap) (by norm_num))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hℓ : ω₁ < ωℓ := by unfold ωℓ; linarith only [hεa]
  have hRθ : ω₁+ε < ω₀/2 := by
    have hu : εa ≤ (ω₀/2-ω₁)/64 := min_le_right _ _
    unfold ε
    linarith only [hGap,hu]
  have hAmp := eventually_lsy_padded_native_rawHeat_shift_bounds hδ hA hβ hω₀ hω₁ hε hℓ hRθ hD
  have hGo := eventually_lsy_goe_endpoint_aligned_shift_support.{0}
    (q:=q/2) (ξ:=β) (β:=β) (ω₀:=ω₀) (ω₁:=ω₁) (K:=2) (S:=S)
    hβ hβq hβq (div_le_div_of_nonneg_right hq₀ (by norm_num)) hω₀₁ hSep (by norm_num) D
  have hClock := eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hℓ hε
  filter_upwards [hAmp,hGo,hClock,eventually_lsy_floor_half_rank_add_one_le hq] with n hAmp hGo hClock hWidth
  intro u G g s N M κ ρ₀ Cghost hG hGδ hg hReg hsLo hsHi hsω₀ hDiag ix hIx hRho
    iy center P t₁ time cutoff f ζx ζy Q _ R t htExact m lo hi hLo hHi v
  let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
  let QP := P.prod Q
  let _ : IsProbabilityMeasure (gaussianFrom u (s:ℝ)) := gaussianFrom_probability _ _
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨_,_,htMax⟩ := dysonPadded_native_nominal_elapsed_bounds n hω₁.le htExact
  have htMax' : t.val ≤ 2*N^(ω₁-1) := htMax.trans (mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hω₁₁)
    (Real.rpow_nonneg hN.le _))
  have hYLaw := (DysonPaddedPairWindow.hasLaw_native_matrixEndpoints u s R t).2
  have hY : HasLaw (fun w => R.nativePath false w t)
      ((gaussianMixture (goe (n+1)) t.val).map ascendingGOEEigenvalue) QP := by
    rw [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1]
    exact hYLaw
  obtain ⟨l,r,hL,hU,_,hGoMass⟩ := hGo t.val t.property.1 htMax'
  obtain ⟨hLeft,hRight⟩ := lsy_inner_native_band_subset_observed_and_fourier
    (lo:=lo) (hi:=hi) hL hU hLo hHi hWidth
  obtain ⟨shiftGood,hGood,hShiftMass,hShiftSmall⟩ := hAmp
    u G g (s:ℝ) hG hGδ hg hReg hsLo hsω₀ hsHi hDiag ix hIx hRho Q
  let Z (w : Ω) := ζx w.1.1-ζy w.1.2
  let bad : Set Ω := {w | ¬(N*(ρ:ℝ)*R.nativePath false w t l+N^β < -S ∧
    S < N*(ρ:ℝ)*R.nativePath false w t r-N^β)}
  have hBad : QP.real bad ≤ N^(-D) := by
    unfold bad
    rw [hρ']
    exact hGoMass (P:=QP) (x:=fun w => R.nativePath false w t) hY
  obtain ⟨good,hGood',hSub,hDisjoint,_,hMass⟩ := exists_measurable_commonGood_of_ae_restrict
    QP (good:=shiftGood) (bad:=bad) hGood.nullMeasurableSet (Properties:=fun _ => True) (ae_of_all _ fun _ => trivial)
  have hMass' : QP.real goodᶜ ≤ 3*N^(-D) :=
    hMass.trans ((add_le_add hShiftMass hBad).trans_eq (by ring))
  have hTime : 0 < time := (Real.rpow_pos_of_pos hN _).trans_le hClock.1
  have hCont : Continuous f := continuous_goeShiftRawHeatProfileTest hTime hρ (hTime.trans_le hClock.2.1) _
  have hZx : Continuous ζx := continuous_finsetSum _ fun i _ =>
    (hCont.comp ((continuous_apply i).comp (continuous_ascendingGOEEigenvalues (n+1)))).sub continuous_const
  have hZy : Continuous ζy := continuous_finsetSum _ fun i _ =>
    (hCont.comp ((continuous_apply i).comp (continuous_ascendingGOEEigenvalues (n+1)))).sub continuous_const
  have hZ : Measurable Z :=
    (hZx.measurable.comp (measurable_fst.comp measurable_fst)).sub
      (hZy.measurable.comp (measurable_snd.comp measurable_fst))
  have hv : AEMeasurable v QP := AEMeasurable.of_eval fun i => by
    have hi := (measurable_pi_apply i).comp_aemeasurable hY.aemeasurable
    change AEMeasurable (fun w => N*(ρ:ℝ)*R.nativePath false w t i+ζx w.1.1-ζy w.1.2) QP
    have h := (hi.const_mul (N*(ρ:ℝ))).add hZ.aemeasurable
    change AEMeasurable (fun w => N*(ρ:ℝ)*R.nativePath false w t i+(ζx w.1.1-ζy w.1.2)) QP at h
    simpa only [← add_sub_assoc] using h
  have hMono : ∀ᵐ w ∂QP.restrict good, Monotone (R.nativePath false w t) :=
    ae_restrict_of_ae ((R.native_selection false).graph.mono fun w hw => by
      have h := hw.2.strictMono t.val t.property
      rw [extendDysonWindowPath_of_mem (NNReal.coe_nonneg _) (R.nativePath false w) t.property] at h
      exact h.monotone)
  have hOutside : ∀ᵐ w ∂QP.restrict good, ∀ i ∉ Finset.Icc l r, S < |v w i| := by
    filter_upwards [hMono,ae_restrict_of_forall_mem hGood' (fun w hw => hw)] with w hMono hw
    have hn : w ∉ bad := Set.disjoint_left.mp hDisjoint hw
    have hBracket : N*(ρ:ℝ)*R.nativePath false w t l+N^β < -S ∧
        S < N*(ρ:ℝ)*R.nativePath false w t r-N^β := of_not_not hn
    have hShift : |Z w| ≤ N^β := (abs_sub _ _).trans (hShiftSmall w (hSub hw))
    intro i hi
    have h := abs_unfolded_shifted_coordinate_gt_of_outside_rank_interval hMono l r (E:=0)
      (mul_nonneg hN.le hρ₀.le) hShift
      (by simpa only [sub_zero] using hBracket.1) (by simpa only [sub_zero] using hBracket.2) i hi
    change S < |N*(ρ:ℝ)*R.nativePath false w t i+ζx w.1.1-ζy w.1.2|
    simpa only [← add_sub_assoc,Z,sub_zero] using h
  rw [goeCentralLabelTuples_eq_orderedFactorialBand]
  have hComp := norm_integral_orderedFactorialBands_sub_le_of_inner_support QP hv
    (Finset.Icc l r) (Finset.Icc lo hi) _ hLeft hRight hF hB hSupport hGood' hOutside
  have hCoef : 0 ≤ 4*N^(k+1)*B := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hN.le _))
    ((norm_nonneg _).trans (hB 0))
  refine hComp.trans ((mul_le_mul_of_nonneg_left hMass' hCoef).trans_eq ?_)
  change 4*N^(k+1)*B*(3*N^(-D)) = 12*B*N^(((k+1:ℕ):ℝ)-D)
  rw [sub_eq_add_neg,Real.rpow_add hN,Real.rpow_natCast]
  ring

end LevyProbe
