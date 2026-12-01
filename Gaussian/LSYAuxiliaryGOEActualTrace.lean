module

public import Gaussian.LSYAuxiliaryGOEInitialPoles
public import Gaussian.DysonPaddedGOEReferenceLaw
public import Gaussian.DysonPaddedTraceUniform
public import Gaussian.LSYInterpolationLabelMeshScale

/-! The actual independent auxiliary GOE interpolation satisfies the closed-time local law.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

set_option maxHeartbeats 900000 in
/-- The same auxiliary GOE pair with an independent Brownian signal gives
the entire positive-height A.7 rectangle from its fixed-start Gaussian law.
The native reference path and the initial chart remain attached to that pair. -/
theorem exists_eventually_lsy_auxiliaryGOE_actualTrace
    {δ σ τ q D : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hσ₁ : σ < 1/4)
    (hτ : 0 < τ) (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (kHeight : ℕ) :
    let c := 1/(2*Real.pi)
    let C := 1/Real.pi
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    let B₁ := 1/c^3
    let B₂ := (3+C)/c^5
    let β := σ/2
    let q' := (q+1)/2
    let d := min (1/4 : ℝ) ((1-q')*a/4)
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
        MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-D) ∧
        (∀ w ∈ good,
          (∀ b, StrictMono (dysonPaddedMatrixStarts b w.1) ∧
            (∀ j, |dysonPaddedMatrixStarts b w.1 j| ≤ N^2+1) ∧ ∀ i, |X b w i| ≤ 4*M^(205:ℝ)) ∧
          ∀ α ∈ Icc (0:ℝ) 1,
            Monotone (v α w) ∧ (∀ i ∈ Icc lo' hi', |v α w i-F i| ≤ M^(β-1)) ∧
            ∀ E ∈ Icc (q'*F lo') (q'*F hi'), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt (κ*t₀) →
              (spectralMeasureStieltjes (μ w α) z).im ≤ U ∧
              ‖∫ x, (spectralCauchyKernel z x)^2 ∂(μ w α)‖ ≤ B/(κ*t₀) ∧
              (∀ u ∈ Ioc (0:ℝ) (d*(κ*G)), (2/L)*u ≤ (μ w α).real (Icc (z.re-u) (z.re+u))) ∧
              (z.im ≤ 11 → V ≤ (spectralMeasureStieltjes (μ w α) z).im)) ∧
        (P.prod Q).real {w | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
          ∃ E ∈ Icc (q*F lo') (q*F hi'), ∃ η ∈ Iη,
          let z := (E:ℂ)+(η:ℂ)*Complex.I
          W*M^σ/(M*η) < ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) w α s) z-
            freeSpectralMeasureStieltjes (μ w α) s z‖} ≤ M^(-D) := by
  intro c C a l L B₁ B₂ β q' d
  let kMesh : ℕ := 212
  let D₀ := D+(kMesh:ℝ)+20
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hq' : q < q' := by unfold q'; linarith only [hq₁]
  have hq'₀ : 0 < q' := hq.trans hq'
  have hq'₁ : q' < 1 := by unfold q'; linarith only [hq₁]
  have ha : 0 < a := by unfold a c C; positivity
  obtain ⟨W,U,B,V,hW,hU,hB,hV,hInit⟩ := exists_eventually_lsy_auxiliaryGOE_initialPoles
    hδ hσ hσ₁ hτ hq'₀ hq'₁ hD₀ kHeight
  have hCastM : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have hCastN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrow := ((tendsto_rpow_neg_atTop hτ).comp hCastN).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  refine ⟨W+1,U,B,V,by positivity,hU,hB,hV,?_⟩
  filter_upwards [hInit, eventually_inv_padded_dimension_le_bulk_sq hδ,
    hCastM.eventually (eventually_lsy_interpolation_labelMesh_scale
      (A:=205) (C:=8) (m:=208) (by norm_num) (by norm_num) (by norm_num) ha hq' hq'₀.le),
    DysonPaddedPairWindow.eventually_normalizedTraceTrack_uniformLaw (D:=D) hσ.le hq'.le hq'₀.le kMesh,
    eventually_ge_atTop (1:ℕ), hGrow] with n hInit hSq hMesh hUniform hn hGrow
  intro G g t₀ T N M κ i₀ p P outer gap Iη hG hGδ hg htL htU hGerr hT hShort
  obtain ⟨k,lo,hi,f,initialGood,hLo,hHi,hCL,hCR,hk,hK,hf,hRank,hFL,hFR,hChart,hMeas,hProb,hData⟩ :=
    hInit G g t₀ hG hGδ hg htL htU hGerr
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (by omega)
  have hM₁ : 1 ≤ M := Nat.one_le_cast.mpr (by omega)
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ]))
  have ht₁ : t₀ ≤ 1 := htU.trans (mul_le_one₀
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ])) (sq_nonneg G)
    (by simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2))
  have hTsmall : T ≤ 1/4 := hShort.trans
    ((mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hN₁) _) ht₁).trans hGrow)
  obtain ⟨hT',hT₁,hRoom⟩ := dysonPadded_normalized_trace_horizon_room hn hT hTsmall
  obtain ⟨Q,hQ,⟨R⟩⟩ := exists_dysonPaddedAuxiliaryGOEPairWindow n 1 (fun _ => i₀) outer
    (show 0 < gap by unfold gap; positivity)
  let _ := hQ
  let A := P.prod Q
  let Ω := UpperEntries (n+1) × UpperEntries (n+1)
  let J := DysonPaddedBrownianSamples n
  let good : Set (Ω × J) := Prod.fst ⁻¹' initialGood
  have hProj : MeasurePreserving (Prod.fst : Ω × J → Ω) A P := measurePreserving_fst
  have hGood : A.real goodᶜ ≤ M^(-D₀) := by
    change A.real (Prod.fst ⁻¹' initialGoodᶜ) ≤ _
    rw [Measure.real,hProj.measure_preimage hMeas.compl.nullMeasurableSet]
    exact hProb
  have hNprob : M^(-D₀) ≤ M^(-D) := Real.rpow_le_rpow_of_exponent_le hM₁
    (by unfold D₀ kMesh; norm_num)
  let lo' := dysonPaddedRank i₀ lo
  let hi' := dysonPaddedRank i₀ hi
  let F := dysonPaddedLabel i₀ f
  have hC : Continuous F := hChart.jointContinuous.comp
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).prodMk continuous_id)
  have hG' : 0 < κ*G := mul_pos hκ hG
  obtain ⟨Lmesh,hLmesh,hSpeed,hDelta,hMargin⟩ := hMesh (κ*G) hG' (hSq G g t₀ hG hg htL htU)
  let X := DysonPaddedPairWindow.normalizedStartPair (center:=fun _ => i₀) (outer:=outer) (gap:=gap)
    (d:=dysonPaddedMatrixStarts) (fun _ => 0)
  let v (α : ℝ) (w : Ω × J) := affineSpectralPosition (X false w) (X true w-X false w) α
  let μ (w : Ω × J) (α : ℝ) := interpolationReferenceMeasure p lo' hi' F (v α w)
  have hI (η : ℝ) (hη : η ∈ Iη) : M⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hσ])).trans hη.1
  have hp : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hInitialSpeed (w : Ω × J) (hw : w ∈ good) (i : Fin (2*n+1)) :
      Real.sqrt M*|X true w i-X false w i| ≤ Lmesh := by
    have h : |X true w i-X false w i| ≤ 8*M^(205:ℝ) := (hData w.1 hw).2.1 i
    calc
      _ ≤ Real.sqrt M*(8*M^(205:ℝ)) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt M*8*(M^(205:ℝ)+1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ ≤ _ := hSpeed
  have hEnds (α : ℝ) (_hα : α ∈ Icc (0:ℝ) 1) :
      affineSpectralPosition F (fun _ => 0) α lo' ≤ -(a*(κ*G)) ∧
      a*(κ*G) ≤ affineSpectralPosition F (fun _ => 0) α hi' := by
    simpa only [affineSpectralPosition,mul_zero,add_zero] using And.intro hFL hFR
  have hNode (s : ℝ) (hs : s ∈ Icc (0:ℝ) (κ*T)) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
      (w : Ω × J) (hw : w ∈ good) :
      (gaussianFrom (diagonalEntries (v α w)) s).real {y |
        ∃ E ∈ Icc (q'*F lo') (q'*F hi'), ∃ η ∈ Iη,
        W*M^σ/(M*η) < ‖traceResolvent y E η-
          freeSpectralMeasureStieltjes (μ w α) s ((E:ℂ)+(η:ℂ)*Complex.I)‖} ≤ M^(-D₀) := by
    have hTime : s/κ ≤ N^(-τ)*t₀ := ((div_le_iff₀ hκ).mpr
      (by simpa only [mul_comm] using hs.2)).trans hShort
    have hEq : dysonPaddedEnergyScale n*(s/κ) = s := by change κ*(s/κ) = s; field_simp
    have h := ((hData w.1 hw).2.2 α hα).2.2.2 (s/κ) (div_nonneg hs.1 hκ.le) hTime
    rw [hEq] at h
    exact h
  have hZeroChart (α : ℝ) : affineSpectralPosition F (fun _ => 0) α = F := by
    funext j
    simp [affineSpectralPosition]
  have hTrace := hUniform R (fun _ => 0) (hLo.trans hHi) hp.1 hp.2 hC.measurable measurable_const
    Iη (F:=W) hT' hT₁ hLmesh good hI hRoom hDelta hMargin (fun _ _ => by simpa only [abs_zero] using hLmesh)
    hGood hInitialSpeed hEnds (fun s hs α hα w hw => by
      dsimp only
      rw [hZeroChart]
      exact hNode s hs α hα w hw)
  refine ⟨k,lo,hi,f,Q,hQ,R,good,hLo,hHi,hCL,hCR,hk,hK,hf,hRank,hFL,hFR,hChart,
    hMeas.preimage measurable_fst,hGood.trans hNprob,?_,?_⟩
  · exact fun w hw => ⟨(hData w.1 hw).1,fun α hα =>
      let h := (hData w.1 hw).2.2 α hα; ⟨h.1,h.2.1,h.2.2.1⟩⟩
  · simpa only [hZeroChart] using hTrace

end LevyProbe
