module

public import Gaussian.LSYAuxiliaryGOEActualTrace
public import Gaussian.DysonPaddedRigidityFromTrace
public import Gaussian.DysonPaddedTraceCap

/-! The actual independent auxiliary GOE interpolation satisfies the original closed-time rigidity bound.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

set_option maxHeartbeats 900000 in
/-- The genuine auxiliary GOE pair has A.7 and A.8 for its continuous
padded interpolation, with one selected path and the original true-rank
predicate at time zero. -/
theorem exists_eventually_lsy_auxiliaryGOE_actualRigidity
    {δ σ ε τ q D : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) :
    let c := 1/(2*Real.pi)
    let C := 1/Real.pi
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    let B₁ := 1/c^3
    let B₂ := (3+C)/c^5
    let β := σ/2
    let q' := (q+1)/2
    let q'' := (q'+1)/2
    let d := min (1/4 : ℝ) ((1-q'')*a/4)
    let kHeight : ℕ := 212
    ∃ W U B V : ℝ, 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ T : ℝ,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      let p := if Even (n+1) then (1:ℝ) else 1/2
      let P := (goe (n+1)).prod (goe (n+1))
      let outer := 2*N^(205:ℝ)
      let gap := N^5
      let Iη := Icc (M^(σ-1)) (M^kHeight)
      0 < G → G ≤ N^(-δ) → N^(δ-1) ≤ g → N^δ*g ≤ t₀ → t₀ ≤ N^(-δ)*G^2 →
      (88*Real.pi)*N^(β-1) ≤ G → 0 ≤ T → T ≤ N^(-τ)*t₀ →
      ∃ k : ℕ, ∃ lo hi : Fin (n+1), ∃ f : ℝ → ℝ,
      ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
      ∃ R : DysonPaddedPairWindow P Q 1 (fun _ => i₀) outer gap dysonPaddedMatrixStarts,
      ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
        let lo' := dysonPaddedRank i₀ lo
        let hi' := dysonPaddedRank i₀ hi
        let mid := dysonPaddedMiddle n
        let F := dysonPaddedLabel i₀ f
        let X := DysonPaddedPairWindow.normalizedStartPair
          (center:=fun _ => i₀) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
        let v α w := affineSpectralPosition (X false w) (X true w-X false w) α
        let μ w α := interpolationReferenceMeasure p lo' hi' F (v α w)
        lo' < mid ∧ mid < hi' ∧ (lo':ℝ) = (mid:ℝ)-(k:ℝ) ∧ (hi':ℝ) = (mid:ℝ)+(k:ℝ) ∧
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧ Continuous f ∧
        (∀ y ∈ Icc (lo:ℝ) (hi:ℝ), |f y| ≤ G/16 ∧ semicircleCumulativeMass (f y) = (y+p)/N) ∧
        F (lo':ℝ) ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F (hi':ℝ) ∧
        LSYMixedInterpolationChartData lo' hi' mid (fun _ => F) (κ*t₀) l L B₁ B₂ (semicircleDensity 0) ∧
        MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2)) ∧
        (∀ w ∈ good,
          (∀ b, StrictMono (dysonPaddedMatrixStarts b w.1) ∧
            (∀ j, |dysonPaddedMatrixStarts b w.1 j| ≤ N^2+1) ∧ ∀ i, |X b w i| ≤ 4*M^(205:ℝ)) ∧
          ∀ α ∈ Icc (0:ℝ) 1,
            Monotone (v α w) ∧ (∀ i ∈ Icc lo' hi', |v α w i-F i| ≤ M^(β-1)) ∧
            (∀ s ∈ Icc (0:ℝ) (κ*T), Monotone (R.normalizedTraceTrack (fun _ => 0) w α s) ∧
              ∀ i, |R.normalizedTraceTrack (fun _ => 0) w α s i| ≤ M^(208:ℝ)) ∧
            ∀ E ∈ Icc (q''*F lo') (q''*F hi'), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt (κ*t₀) →
              (spectralMeasureStieltjes (μ w α) z).im ≤ U ∧
              ‖∫ x, (spectralCauchyKernel z x)^2 ∂(μ w α)‖ ≤ B/(κ*t₀) ∧
              (∀ u ∈ Ioc (0:ℝ) (d*(κ*G)), (2/L)*u ≤ (μ w α).real (Icc (z.re-u) (z.re+u))) ∧
              (z.im ≤ 11 → V ≤ (spectralMeasureStieltjes (μ w α) z).im)) ∧
        (P.prod Q).real {w | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
          ∃ E ∈ Icc (q'*F lo') (q'*F hi'), ∃ η ∈ Iη,
          let z := (E:ℂ)+(η:ℂ)*Complex.I
          W*M^σ/(M*η) < ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) w α s) z-
            freeSpectralMeasureStieltjes (μ w α) s z‖} ≤ M^(-(D+2)) ∧
        (P.prod Q).real {w | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T), ∃ i : Fin (2*n+1),
          ∃ hμ : IsProbabilityMeasure (μ w α), let _ := hμ
          let γ := fun s => classicalSpectralLocation
            (fun E => (freeSpectralMeasureLaw (μ w α) s).real (Iic E)) (((i:ℝ)+p)/M)
          γ 0 ∈ Icc (q*F lo') (q*F hi') ∧ M^(ε-1) <
            |R.normalizedTraceTrack (fun _ => 0) w α s i-γ s|} ≤ M^(-D) := by
  intro c C a l L B₁ B₂ β q' q'' d kHeight
  have ha : 0 < a := by unfold a c C; positivity
  have hl : 0 < l := by unfold l C; positivity
  have hL : 0 < L := by unfold L c; positivity
  have hq' : q < q' := by unfold q'; linarith only [hq₁]
  have hq'₀ : 0 < q' := hq.trans hq'
  have hq'₁ : q' < 1 := by unfold q'; linarith only [hq₁]
  have hq'' : q' ≤ q'' := by unfold q''; linarith only [hq'₁]
  have hq''₁ : q'' < 1 := by unfold q''; linarith only [hq'₁]
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hσ₁ := hσe.trans_le (min_le_right _ _)
  have hβ : 0 ≤ β := (half_pos hσ).le
  have hβ₁ : β < 1/2 := (half_lt_self hσ).trans (hσ₁.trans (by norm_num))
  obtain ⟨W,U,B,V,hW,hU,hB,hV,hActual⟩ := exists_eventually_lsy_auxiliaryGOE_actualTrace
    hδ hσ hσ₁ hτ hq'₀ hq'₁ (by positivity : 0 ≤ D+3) kHeight
  have hA8 := eventually_measureReal_dysonPadded_actualRigidity_of_localLaw
    (β:=β) (W:=W) (D:=D) (a:=a) (d:=d) (P:=B) (K:=2/L) (A:=208)
    hδ hβ hβ₁ hε hσ hσe hq hq' hq'₁ ha hd hl hL
    (by positivity) hU.le hB.le (by norm_num) hW.le kHeight (by unfold kHeight; norm_num) (by unfold kHeight; norm_num)
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrow := ((tendsto_rpow_neg_atTop hτ).comp hCast).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  refine ⟨W,U,B,V,hW,hU,hB,hV,?_⟩
  filter_upwards [hActual,hA8,DysonPaddedPairWindow.eventually_normalizedTraceTrack_good_support (D+2),
    hGrow,eventually_ge_atTop (1:ℕ)] with n hActual hA8 hSupport hGrow hn
  intro G g t₀ T N M κ i₀ p P outer gap Iη hG hGδ hg htL htU hGerr hT hShort
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (by omega)
  have hM₃ : 3 ≤ M := by unfold M; exact_mod_cast (show 3 ≤ 2*n+1 by omega)
  have hM₁ : 1 ≤ M := (by norm_num : (1:ℝ)≤3).trans hM₃
  have hκ := dysonPaddedEnergyScale_pos n
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))
  have ht₀ : 0 < t₀ := (mul_pos (Real.rpow_pos_of_pos hN _) ((Real.rpow_pos_of_pos hN _).trans_le hg)).trans_le htL
  have ht₁ : t₀ ≤ 1 := htU.trans ((mul_le_of_le_one_left (sq_nonneg G)
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))).trans
      (by simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2))
  have hTime : T ≤ t₀ := hShort.trans (mul_le_of_le_one_left ht₀.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hτ.le)))
  have hTimeQ : κ*T ≤ 1/4 := (mul_le_of_le_one_left hT (dysonPaddedEnergyScale_bounds n).2).trans
    (hShort.trans ((mul_le_of_le_one_right (Real.rpow_nonneg hN.le _) ht₁).trans hGrow))
  obtain ⟨k,lo,hi,f,Q,hQ,R,starting,hLo,hHi,hCL,hCR,hk,hK,hf,hRank,hFL,hFR,hChart,hStart,hStartP,hData,hTrace⟩ :=
    hActual G g t₀ T hG hGδ hg htL htU hGerr hT hShort
  let _ := hQ
  let A := P.prod Q
  let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
  let lo' := dysonPaddedRank i₀ lo
  let hi' := dysonPaddedRank i₀ hi
  let mid := dysonPaddedMiddle n
  let F := dysonPaddedLabel i₀ f
  let X := DysonPaddedPairWindow.normalizedStartPair (center:=fun _ => i₀) (outer:=outer) (gap:=gap)
    (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  let v (α : ℝ) (w : Ω) := affineSpectralPosition (X false w) (X true w-X false w) α
  let μ (w : Ω) (α : ℝ) := interpolationReferenceMeasure p lo' hi' F (v α w)
  let z := R.normalizedTraceTrack (fun _ => 0)
  have hStartCap (w : Ω) (hw : w ∈ starting) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (i : Fin (2*n+1)) :
      |v α w i| ≤ 4*M^(205:ℝ) := by
    have hEq : v α w i = α*X true w i+(1-α)*X false w i := by unfold v affineSpectralPosition; simp only [Pi.sub_apply]; ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    have hb : 0 ≤ 1-α := sub_nonneg.mpr hα.2
    rw [abs_mul,abs_mul,abs_of_nonneg hα.1,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (((hData w hw).1 true).2.2 i) hα.1)
      (mul_le_mul_of_nonneg_left (((hData w hw).1 false).2.2 i) hb)).trans_eq (by ring)
  obtain ⟨good,hGood,hSub,hGoodP,hMotion⟩ := hSupport R (fun _ => 0) (H:=205) (by norm_num) starting hStart
    (by simpa only [show D+2+1=D+3 by ring] using hStartP) hStartCap
  have hTraceP := hTrace.trans (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith : -(D+3) ≤ -(D+2)))
  have hCut : lo' < hi' := hLo.trans hHi
  have hF : Continuous F := hChart.jointContinuous.comp
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)
  have hp : p ∈ Ioc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hPath (w : Ω) (hw : w ∈ good) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (κ*T)) :
      Monotone (z w α s) ∧ ∀ i, |z w α s i| ≤ M^(208:ℝ) := by
    simpa only [show (205:ℝ)+3=208 by norm_num] using hMotion w hw α hα s ⟨hs.1,hs.2.trans hTimeQ⟩
  refine ⟨k,lo,hi,f,Q,hQ,R,good,hLo,hHi,hCL,hCR,hk,hK,hf,hRank,hFL,hFR,hChart,hGood,hGoodP,?_,hTraceP,?_⟩
  · intro w hw
    have h := hData w (hSub hw)
    refine ⟨h.1,fun α hα => ?_⟩
    obtain ⟨hMono,hMatch,hPole⟩ := h.2 α hα
    exact ⟨hMono,hMatch,hPath w hw α hα,hPole⟩
  apply hA8 hCut hp (fun _ => F) v z G g t₀ T hG hG₁ hg htL htU hT hTime (good:=good)
  · intro α hα
    have h := hChart.chart α hα
    refine ⟨hF,h.1,hFL,hFR,?_,fun x hx => ⟨(h.2.2 x hx).1,(h.2.2 x hx).2.2.2.1⟩⟩
    intro x hx
    have hb := abs_dysonPaddedLabel_le_of_native i₀ lo hi (fun j hj => (hRank j hj).1) x hx
    exact hb.trans (by linarith only [show 0 ≤ κ*G from mul_nonneg hκ.le hG.le])
  · exact hGoodP
  · intro w hw α hα
    obtain ⟨hMono,hMatch,hPole⟩ := (hData w (hSub hw)).2 α hα
    refine ⟨hMono,hMatch,?_,?_,?_⟩
    · intro i
      have h := abs_dysonPaddedTrace_le_of_displacement (x:=v α w i) (y:=v α w i)
        hM₃ (A:=205) (by norm_num) (hStartCap w (hSub hw) α hα i) (by rw [sub_self,abs_zero]; positivity)
      exact (by simpa only [show (205:ℝ)+3=208 by norm_num] using h : |v α w i| ≤ M^(208:ℝ)).trans
        (le_add_of_nonneg_right (sq_nonneg M))
    · intro s hs
      have h := hPath w hw α hα s hs
      exact ⟨h.1,fun i => (h.2 i).trans (le_add_of_nonneg_right (sq_nonneg M))⟩
    · intro E hE w' hw' hWE
      have hNeg : F lo' ≤ 0 := hFL.trans (neg_nonpos.mpr (by positivity))
      have hPos : 0 ≤ F hi' := (by positivity : 0 ≤ a*(κ*G)).trans hFR
      have hE' : E ∈ Icc (q''*F lo') (q''*F hi') := ⟨(mul_le_mul_of_nonpos_right hq'' hNeg).trans hE.1,
        hE.2.trans (mul_le_mul_of_nonneg_right hq'' hPos)⟩
      obtain ⟨hIm,hSq,hMass,_⟩ := hPole E hE' w' hw' hWE
      exact ⟨hIm,hSq,hMass⟩
  · exact hTraceP

end LevyProbe
