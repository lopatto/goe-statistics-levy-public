module

public import Gaussian.LSYPaddedNativeChartProvenance
public import Gaussian.DysonPaddedGaussianStartData
public import Gaussian.DysonPaddedPolynomialStart
public import Gaussian.DysonPaddedTraceUniform
public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.DysonPaddedMixedNativeConditionalTrace
public import Gaussian.LSYInterpolationLabelMeshScale
public import Gaussian.LSYInterpolationInitialSeparation

/-! LSY (A.7) on the actual padded continuation at an arbitrary original deformed rank. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The local density and first two resolvent requirements for the
actual mixed reference on a fixed energy window. -/
def lsyPaddedLocalPoleBounds (μ : Measure ℝ) (J : Set ℝ) (t₀ r L U B V : ℝ) : Prop :=
  ∀ E ∈ J, ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt t₀ →
    (spectralMeasureStieltjes μ w).im ≤ U ∧
    ‖∫ z, (spectralCauchyKernel w z)^2 ∂μ‖ ≤ B/t₀ ∧
    (∀ u ∈ Ioc (0:ℝ) r, (2/L)*u ≤ μ.real (Icc (w.re-u) (w.re+u))) ∧
    (w.im ≤ 11 → V ≤ (spectralMeasureStieltjes μ w).im)

/-- The original regular diagonal start and independent GOE start give
an all-time, all-label trace bound on the actual two-center padded carrier.
The same witness preserves its exact native chart and parity. -/
theorem exists_eventually_lsy_padded_originalTrace_and_nativeChart
    {δ A σ τ q D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hσ : 0 < σ) (hσ₁ : σ < 1/4) (hτ : 0 < τ)
    (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (kHeight : ℕ) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    let C := max (A/Real.pi) (1/Real.pi)
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    let Cghost := max (A+3) 5
    let q' := (q+1)/2
    let rCut := min (1/4 : ℝ) ((1-q')*a/4)
    ∃ B₁ B₂ W U B V : ℝ,
      0 < a ∧ 0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
      0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
      RegularAt u 0 G g 10 A → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
      (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ (ix iy : Fin (n+1)), iy.val = n/2 → freeClassicalLocation u (t₀:ℝ) ix = 0 →
        freeDensity u t₀ 0 = semicircleDensity 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let p := if Even (n+1) then (1:ℝ) else 1/2
      let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
      let outer := 2*N^(Cghost+200)
      let gap := N^5
      let Iη := Icc (M^(σ-1)) (M^kHeight)
      ∃ lo hi : Fin (2*n+1), ∃ X Y : ℝ → ℝ,
        lo < hi ∧ dysonPaddedMiddle n ∈ Icc lo hi ∧
        Continuous X ∧ Continuous Y ∧ X (dysonPaddedMiddle n:ℝ) = 0 ∧ Y (dysonPaddedMiddle n:ℝ) = 0 ∧
        (∀ α ∈ Icc (0:ℝ) 1,
          let ψ := affineSpectralPosition Y (fun x => X x-Y x) α
          ψ lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ hi ∧
          Continuous ψ ∧ StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) ∧
          (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ x| ≤ κ*G/16) ∧
          (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), ∀ y ∈ Icc (lo:ℝ) (hi:ℝ),
            |ψ x-ψ y| ≤ (L/M)*|x-y|) ∧
          deriv ψ (dysonPaddedMiddle n:ℝ) = (M*semicircleDensity 0)⁻¹ ∧
          ∀ x ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
            DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc (l/M) (L/M) ∧
            |deriv (deriv ψ) x| ≤ B₁/(M^2*(κ*(t₀:ℝ))) ∧
            |deriv (deriv (deriv ψ)) x| ≤ B₂/(M^3*(κ*(t₀:ℝ))^2)) ∧
        LSYPaddedNativeChartProvenance u (t₀:ℝ) G center lo hi X Y ∧
        ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
        ∀ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
        ∀ T : ℝ, 0 ≤ T → T ≤ N^(-τ)*(t₀:ℝ) →
          let X₀ := DysonPaddedPairWindow.normalizedStartPair
            (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
          let ψ := fun α => affineSpectralPosition Y (fun x => X x-Y x) α
          let d (α : ℝ) ω := affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α
          let μ ω α := interpolationReferenceMeasure p lo hi (ψ α) (d α ω)
          ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
            MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-D) ∧
            (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1,
              Monotone (d α ω) ∧
              (∀ i ∈ Icc lo hi, |d α ω i-ψ α i| ≤ M^(σ/2-1)) ∧
              (∀ i, |d α ω i| ≤ 4*M^(Cghost+200)) ∧
              lsyPaddedLocalPoleBounds (μ ω α) (Icc (q*ψ α lo) (q*ψ α hi))
                (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ E ∈ Icc (q*ψ α lo) (q*ψ α hi), ∃ η ∈ Iη,
              let z := (E:ℂ)+(η:ℂ)*Complex.I
              W*M^σ/(M*η) <
                ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) ω α s) z-
                  freeSpectralMeasureStieltjes (μ ω α) s z‖} ≤ M^(-D) := by
  intro c C a l L Cghost q' rCut
  let β := σ/2
  have hβ : 0 < β := half_pos hσ
  have hβσ : β < σ := half_lt_self hσ
  have hβ₁ : β < 1/2 := hβσ.trans (hσ₁.trans (by norm_num))
  have hq' : q < q' := by unfold q'; linarith only [hq₁]
  have hq'₀ : 0 < q' := hq.trans hq'
  have hq'₁ : q' < 1 := by unfold q'; linarith only [hq₁]
  have hA₀ : 0 ≤ A := (zero_lt_one.trans hA).le
  have hC₀ : 5 ≤ Cghost := le_max_right _ _
  have hAC : A ≤ Cghost := (le_add_of_nonneg_right (by norm_num)).trans (le_max_left _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (Cghost+202)
  let k := m+4
  let Dnode := D+(k:ℝ)+20
  have hDnode : 0 ≤ Dnode := by unfold Dnode; positivity
  obtain ⟨B₁,B₂,ha,hl,hL,hB₁,hB₂,hChart⟩ :=
    exists_eventually_lsy_padded_normalizedInitialChart hδ hA
  obtain ⟨Cenv,hCenv,hStarts⟩ := exists_eventually_lsy_paddedNativeStartData_gaussianFrom
    (q:=1/16) hδ hA (by norm_num) (by norm_num) hβ (hβ₁.trans (by norm_num)) (by positivity : 0 ≤ Dnode+1)
  obtain ⟨W,hW,hConditional⟩ :=
    exists_eventually_gaussianFrom_lsyPaddedMixed_closedTimeLaw
      (β:=β) (θ:=σ) (ε:=σ) (q:=q') (l:=l) (L:=L) (B₁:=B₁) (B₂:=B₂)
      (Ux:=2*A) (Uy:=3) (c:=1/(3*A)) (C:=Cenv)
      hδ hβ.le hβ₁ hβσ hβσ (hσ₁.trans (by norm_num)) hτ hDnode hq'₀ hq'₁ ha hl hL
      (by positivity) (by norm_num) (by positivity) hCenv.le kHeight
  have hCutPos : 0 < rCut := lt_min (by norm_num) (by positivity)
  obtain ⟨U,B,V,hU,hB,hV₀,hPole⟩ := exists_eventually_dysonPaddedMixed_referencePoles
    (B₁:=B₁) (B₂:=B₂) (Ux:=2*A+1) (Uy:=3+1) (c:=1/(3*A)) (C:=Cenv)
    hδ hβ.le hq'₀ hq'₁ ha hl hL (by positivity) (by norm_num) (by positivity) hCenv.le
  have hCastN : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hCastM : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hGrow := ((tendsto_rpow_neg_atTop hτ).comp (tendsto_natCast_atTop_atTop.comp hCastN)).eventually_le_const
    (by norm_num : (0:ℝ)<1/4)
  refine ⟨B₁,B₂,W+1,U,B,V,ha,hl,hL,hB₁,hB₂,by linarith only [hW],hU,hB,hV₀,?_⟩
  have hPoleData := hPole.and (eventually_dysonPadded_mixed_margins hδ hβ.le hβ₁ hCutPos hL.le)
  refine hPoleData.mp ?_
  filter_upwards [hChart,hCastN.eventually hStarts,hConditional,
    hCastN.eventually (eventually_lsy_interpolation_initial_separation
      (β:=β) (L:=0) (a:=1/4) hδ hβ.le hβ₁ le_rfl (by norm_num)),
    hCastM.eventually (eventually_lsy_interpolation_labelMesh_scale
      (A:=Cghost+200) (C:=8) (a:=a) (m:=m) (by linarith only [hm]) (by positivity) (by norm_num) ha hq' hq'₀.le),
    eventually_inv_padded_dimension_le_bulk_sq hδ,
    eventually_abs_dysonPaddedCenteredStart_le hA₀ hAC hC₀ hCenv.le,
    eventually_dysonPadded_probability_budget hDnode,
    DysonPaddedPairWindow.eventually_normalizedTraceTrack_uniformLaw hσ.le hq'.le hq'₀.le k,
    eventually_ge_atTop (1:ℕ),hGrow]
    with n hChart hStarts hConditional hSep hMesh hIg hPol hPr hUniform hn hGrow
  rintro ⟨hPole,hPoleMargin⟩
  intro u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
    center N M κ p P outer gap Iη
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast (by omega : 1 ≤ n+1)
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))
  obtain ⟨_,hgG,hT₀,ht₀₁',_,hWeyl,hError⟩ := hSep G g (t₀:ℝ) hG hG₁ hg ht₀₁ ht₀₂
  have hError' : N^(β-1) ≤ G := by simpa only [zero_div,add_zero] using
    (hError.trans (mul_le_of_le_one_left hG.le (by norm_num : (1:ℝ)/4 ≤ 1)))
  have hp : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  obtain ⟨l₀,h₀,f,hCut,hMid,hYl,hYh,hNativeX,hNativeY,hCharts,hRegChart⟩ :=
    hChart u G g (t₀:ℝ) hG hG₁ hg hReg ht₀₁ ht₀₂ hDiag hT₀ ix iy hIy hCenter hDensity
  let lo := dysonPaddedRank ix (l₀ true)
  let hi := dysonPaddedRank ix (h₀ true)
  let F (b : Bool) := dysonPaddedLabel (center b) (f b)
  let X := F true
  let Y := F false
  let ψ := fun α => affineSpectralPosition Y (fun x => X x-Y x) α
  have hEnds (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) : ψ α lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ α hi := by
    have hEq (x : ℝ) : ψ α x = α*X x+(1-α)*Y x := by unfold ψ affineSpectralPosition; ring
    rw [hEq,hEq]
    have hα' : 0 ≤ 1-α := sub_nonneg.2 hα.2
    exact ⟨(add_le_add (mul_le_mul_of_nonneg_left (hCharts true).2.2.1 hα.1)
      (mul_le_mul_of_nonneg_left (hCharts false).2.2.1 hα')).trans_eq (by ring),
      (le_of_eq (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_left (hCharts true).2.2.2.1 hα.1)
        (mul_le_mul_of_nonneg_left (hCharts false).2.2.2.1 hα'))⟩
  refine ⟨lo,hi,X,Y,hCut,hMid,(hCharts true).1,(hCharts false).1,(hCharts true).2.1,(hCharts false).2.1,?_,?_,?_⟩
  · intro α hα Ψ
    have h := hRegChart α hα
    refine ⟨(hEnds α hα).1,(hEnds α hα).2,h.1,h.2.1,?_,h.2.2⟩
    intro x hx
    have hEq : Ψ x = α*X x+(1-α)*Y x := by unfold Ψ affineSpectralPosition; ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    have hα' : 0 ≤ 1-α := sub_nonneg.2 hα.2
    rw [abs_mul,abs_mul,abs_of_nonneg hα.1,abs_of_nonneg hα']
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hCharts true).2.2.2.2 x hx) hα.1)
      (mul_le_mul_of_nonneg_left ((hCharts false).2.2.2.2 x hx) hα')).trans_eq (by ring)
  · refine ⟨l₀,h₀,f,?_,rfl,rfl,hNativeX,hNativeY⟩
    intro b
    cases b
    · exact ⟨hYl,hYh⟩
    · exact ⟨rfl,rfl⟩
  · intro Q _ R T hT hShort X₀ ψ' d μ
    have hGcut : (κ*G)>0 := mul_pos hκ hG
    obtain ⟨Lmesh,hLmesh,hStartSpeed,hDelta,hMargin⟩ := hMesh (κ*G) hGcut (hIg G g t₀ hG hg ht₀₁ ht₀₂)
    have hTsmall : T ≤ 1/4 := hShort.trans ((mul_le_of_le_one_right (by positivity) ht₀₁').trans hGrow)
    obtain ⟨hT',hT₁,hRoom⟩ := dysonPadded_normalized_trace_horizon_room hn hT hTsmall
    obtain ⟨nativeGood,hNativeGood,hProb,hGood⟩ :=
      hStarts u G g t₀ hG hG₁ hg hReg ht₀₁ ht₀₂ hDiag hgG
        (hWeyl.trans_eq (by ring)) hError' (l₀ true) (h₀ true) (l₀ false) (h₀ false) iy p
         (f true) (f false) hp (by simpa only [Nat.add_sub_cancel] using hIy)
         (by rw [show (1:ℝ)/16*G=G/16 by ring]; exact hNativeX)
         (by rw [show (1:ℝ)/16*G=G/16 by ring]; exact hNativeY)
    let P' := P.prod Q
    let Ω := UpperEntries (n+1) × UpperEntries (n+1)
    let S := DysonPaddedBrownianSamples n
    let x (b : Bool) (v : Ω) := dysonPaddedMatrixStarts b v
    have hxTrue (v : Ω) : x true v = ascendingGOEEigenvalue v.1 := rfl
    have hxFalse (v : Ω) : x false v = ascendingGOEEigenvalue v.2 := rfl
    let strict : Set Ω := {v | ∀ b, StrictMono (x b v)}
    have hxM (b : Bool) : Measurable (x b) := by
      cases b
      · exact (continuous_ascendingGOEEigenvalues (n+1)).measurable.comp measurable_snd
      · exact (continuous_ascendingGOEEigenvalues (n+1)).measurable.comp measurable_fst
    have hsM : MeasurableSet strict := by
      have hEq : strict = ⋂ b, ⋂ i, ⋂ j, if i < j then {v : Ω | x b v i < x b v j} else univ := by
        ext v
        simp only [strict,mem_ofPred_eq,StrictMono,mem_iInter]
        refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun j => ?_
        by_cases hij : i < j <;> simp [hij]
      rw [hEq]
      apply MeasurableSet.iInter
      intro b
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      split_ifs
      · exact measurableSet_lt ((measurable_pi_apply i).comp (hxM b))
          ((measurable_pi_apply j).comp (hxM b))
      · exact MeasurableSet.univ
    have hAEx (b : Bool) : ∀ᵐ v ∂P, StrictMono (x b v) := by
      cases b
      · exact measurePreserving_snd.quasiMeasurePreserving.ae (goe_ae_strictMono_ascendingGOEEigenvalue (n+1))
      · exact measurePreserving_fst.quasiMeasurePreserving.ae
          (gaussianFrom_ae_strictMono_ascendingGOEEigenvalue u hT₀)
    let good : Set (Ω × S) := Prod.fst ⁻¹' (nativeGood∩strict)
    have hGoodM : MeasurableSet good := (hNativeGood.inter hsM).preimage measurable_fst
    have hProd : MeasurePreserving (Prod.fst : Ω × S → Ω) P' P := measurePreserving_fst
    have hsAE : ∀ᵐ v ∂P', v.1 ∈ strict := hProd.quasiMeasurePreserving.ae (ae_all_iff.2 hAEx)
    have he : goodᶜ =ᵐ[P'] Prod.fst ⁻¹' nativeGoodᶜ := by
      filter_upwards [hsAE] with v hv
      simp only [good,mem_compl_iff,mem_preimage,mem_inter_iff,hv,and_true]
    have hGoodPr : P'.real goodᶜ ≤ M^(-Dnode) := by
      rw [measureReal_congr he,Measure.real,hProd.measure_preimage hNativeGood.compl.nullMeasurableSet]
      exact hProb.trans hPr
    have hGap : 0 < gap := by unfold gap; positivity
    have hOuter : 1 ≤ outer := by
      have h := Real.one_le_rpow hN₁ (by positivity : 0 ≤ Cghost+200)
      dsimp only [outer]
      linarith only [h]
    let ghostOuter (b : Bool) (v : Ω × S) := dysonPaddedAdaptiveOuter outer (x b v.1)
    have hOut (b : Bool) (v : Ω × S) : 1 ≤ ghostOuter b v := hOuter.trans (le_max_left ..)
    have hStartDef (b : Bool) (v : Ω × S) :
        X₀ b v = dysonPaddedCenteredInput (center b) (ghostOuter b v) gap 0 (x b v.1) := rfl
    have hNativeData (v : Ω × S) (hv : v ∈ good) := hGood v.1 hv.1
    have hMono (v : Ω × S) (hv : v ∈ good) (b : Bool) : Monotone (X₀ b v) := by
      rw [hStartDef]
      have h := strictMono_dysonPaddedAdaptiveStart (center b) outer hGap (hv.2 b)
      intro i j hij
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (h.monotone hij) 0) hκ.le
    have hMatch (v : Ω × S) (hv : v ∈ good) (b : Bool) (j : Fin (2*n+1)) (hj : j ∈ Icc lo hi) :
        |X₀ b v j-F b j| ≤ κ*N^(β-1) := by
      rw [hStartDef]
      change |dysonPaddedCenteredInput (center b) (ghostOuter b v) gap 0 (x b v.1) j-
        dysonPaddedLabel (center b) (f b) j| ≤ _
      have hh : j ∈ Icc (dysonPaddedRank (center b) (l₀ b)) (dysonPaddedRank (center b) (h₀ b)) := by
        cases b
        · have hL : dysonPaddedRank (center false) (l₀ false) = lo := hYl.symm
          have hH : dysonPaddedRank (center false) (h₀ false) = hi := hYh.symm
          rwa [hL,hH]
        · exact hj
      apply abs_dysonPaddedCenteredInput_sub_label_le _ _ _ _ _ _ j hh
      intro i hi'
      cases b
      · rw [sub_zero,hxFalse]
        exact (hNativeData v hv).2.1 i hi'
      · rw [sub_zero,hxTrue]
        exact (hNativeData v hv).1 i hi'
    have hBound (v : Ω × S) (hv : v ∈ good) := hPol center (fun b => x b v.1)
      (fun i => ((hNativeData v hv).2.2.2.2.2 i).1) (fun i => ((hNativeData v hv).2.2.2.2.2 i).2)
    have hV (t : ℝ) (ht : t ∈ Icc (lo:ℝ) (hi:ℝ)) : |X t-Y t| ≤ Lmesh := by
      have h := abs_sub_le (X t) (0:ℝ) (Y t)
      simp only [sub_zero,zero_sub,abs_neg] at h
      have hBound' : |X t|+|Y t| ≤ 1 := by
        have hx' := (hCharts true).2.2.2.2 t ht
        have hy' := (hCharts false).2.2.2.2 t ht
        have hκG := mul_le_one₀ (dysonPaddedEnergyScale_bounds n).2 hG.le hG₁
        linarith only [hx',hy',hκG]
      have hBig : 1 ≤ Real.sqrt M*8*(M^(Cghost+200)+1) := by
        have hOne : 1 ≤ Real.sqrt M := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM₁
        have hPow : 0 ≤ M^(Cghost+200) := by positivity
        nlinarith only [hOne,hPow,mul_nonneg (sub_nonneg.2 hOne) hPow]
      exact h.trans (hBound'.trans (hBig.trans hStartSpeed))
    have hInitialSpeed (v : Ω × S) (hv : v ∈ good) (i : Fin (2*n+1)) :
        Real.sqrt M*|X₀ true v i-X₀ false v i| ≤ Lmesh := by
      calc
        _ ≤ Real.sqrt M*(8*M^(Cghost+200)) := mul_le_mul_of_nonneg_left ((hBound v hv).2 i) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt M*8*(M^(Cghost+200)+1) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ ≤ _ := hStartSpeed
    have hI (η : ℝ) (hη : η ∈ Iη) : M⁻¹ ≤ η := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hσ])).trans hη.1
    have hNode (s : ℝ) (hs : s ∈ Icc (0:ℝ) (κ*T)) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
        (v : Ω × S) (hv : v ∈ good) :
        (gaussianFrom (diagonalEntries (d α v)) s).real {y |
          ∃ E ∈ Icc (q'*ψ' α lo) (q'*ψ' α hi), ∃ η ∈ Iη,
          W*M^σ/(M*η) < ‖traceResolvent y E η-
            freeSpectralMeasureStieltjes (μ v α) s ((E:ℂ)+(η:ℂ)*Complex.I)‖} ≤ M^(-Dnode) := by
      have hTime : s/κ ≤ N^(-τ)*(t₀:ℝ) :=
        ((div_le_iff₀ hκ).2 (by simpa only [mul_comm] using hs.2)).trans hShort
      have hUpperX := fun η hη => ((hNativeData v hv).2.2.1 η hη).1
      have hUpperY := fun η hη => ((hNativeData v hv).2.2.1 η hη).2
      have hLower := (hNativeData v hv).2.2.2.1
      have hEnvelope := (hNativeData v hv).2.2.2.2.1
      have hBoundX (i : ℝ) (hi' : i ∈ Icc (lo:ℝ) (hi:ℝ)) : |X i| ≤ (κ*G)/4 :=
        ((hCharts true).2.2.2.2 i hi').trans (by linarith only [hGcut])
      have hBoundY (i : ℝ) (hi' : i ∈ Icc (lo:ℝ) (hi:ℝ)) : |Y i| ≤ (κ*G)/4 :=
        ((hCharts false).2.2.2.2 i hi').trans (by linarith only [hGcut])
      have hP := hRegChart α hα
      have hh := hConditional hCut hMid hp.1 hp.2 ix iy hIy (ghostOuter true v) (ghostOuter false v) gap 0 G g (t₀:ℝ)
        (x true v.1) (x false v.1) hGap.le (by simpa only [abs_zero,zero_add] using hOut true v)
        (hOut false v) hG hGδ hg ht₀₁ ht₀₂ (by simpa only [abs_zero] using hG.le)
        (by simpa only [sub_zero,hxTrue] using hUpperX)
        hUpperY (by simpa only [sub_zero,hxTrue] using hLower) (fX:=X) (fY:=Y) hα
        hEnvelope (hCharts true).2.1 hBoundX hBoundY
        (hCharts true).2.2.1 (hCharts false).2.2.1 (hCharts true).2.2.2.1 (hCharts false).2.2.2.1
        (hMono v hv true) (hMono v hv false) (hMatch v hv true) (hMatch v hv false)
        hP.1.measurable hP.1.continuousOn hP.2.1 hP.2.2.1 hP.2.2.2.2
        (s/κ) (div_nonneg hs.1 hκ.le) hTime
      have he : dysonPaddedEnergyScale n*(s/κ) = s := by
        change κ*(s/κ) = s
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hκ.ne']
      rw [he] at hh
      exact hh
    have hPoleAt (v : Ω × S) (hv : v ∈ good) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) :
        lsyPaddedLocalPoleBounds (μ v α) (Icc (q*ψ' α lo) (q*ψ' α hi))
          (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V := by
      have hκB := dysonPaddedEnergyScale_bounds n
      have hRδ : κ*G ≤ N^(-δ) := (mul_le_of_le_one_left hG.le hκB.2).trans hGδ
      obtain ⟨htPos,_,hTr,hRoot,hSmall,hMicro⟩ :=
        hPoleMargin G g (t₀:ℝ) hG hG₁ hg ht₀₁ ht₀₂
      have hR₁ : rCut ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hE : κ*N^(β-1) ≤ κ*G := hMicro.trans (mul_le_of_le_one_left hGcut.le hR₁)
      have hRank := dysonPadded_scale_rank_error_le n hβ.le
      have hUpperX := fun η hη => ((hNativeData v hv).2.2.1 η hη).1
      have hUpperY := fun η hη => ((hNativeData v hv).2.2.1 η hη).2
      have hLower := (hNativeData v hv).2.2.2.1
      have hEnvelope := (hNativeData v hv).2.2.2.2.1
      have hXPoisson := dysonPadded_nativeCenterPoisson_bounds (E:=0) ix (x true v.1)
        hGap.le (by simpa only [abs_zero,zero_add] using hOut true v) hG
        (by simpa only [sub_zero,hxTrue] using hUpperX)
        (by simpa only [sub_zero,hxTrue] using hLower)
      have hYPoisson := dysonPadded_nativeCenterPoisson_bounds (E:=0) iy (x false v.1)
        hGap.le (by simpa only [abs_zero,zero_add] using hOut false v) hG (c:=0) (H:=0)
        (by simpa only [sub_zero,hxFalse] using hUpperY)
        (fun η hη => (hG.not_ge (hη.1.trans hη.2)).elim)
      have hXfloor (η : ℝ) (hη : η ∈ Icc (κ*G) (1/4 : ℝ)) :
          1/(3*A) ≤ (stieltjesVector (X₀ true v) ⟨0,η⟩).im := by
        exact hXPoisson.2 η ⟨hη.1,hη.2.trans (by linarith only [hκB.1])⟩
      have hRange (b : Bool) (u : ℝ) (hu : u ∈ Icc (lo:ℝ) (hi:ℝ)) : |F b u| ≤ (κ*G)/4 :=
        ((hCharts b).2.2.2.2 u hu).trans (by linarith only [hGcut])
      have hP := hRegChart α hα
      have hAll := hPole hCut hMid hp.1 hp.2 iy hIy (ghostOuter false v) gap (x false v.1)
        (hMono v hv true) (fX:=X) (fY:=Y) hα hGcut hRδ htPos hE
        hEnvelope (hCharts true).2.1 (hRange true) (hRange false)
        (hCharts true).2.2.1 (hCharts false).2.2.1 (hCharts true).2.2.2.1 (hCharts false).2.2.2.1
        hXPoisson.1 hXfloor hTr hRoot hSmall
        (fun i hi' => (hMatch v hv true i hi').trans hRank)
        (fun i hi' => (hMatch v hv false i hi').trans hRank) (hMono v hv false) hYPoisson.1
        hP.1.measurable hP.1.continuousOn hP.2.1 hP.2.2.1 hP.2.2.2.2
      intro E hE' w hw hW
      have hLo : ψ' α lo ≤ 0 := (hEnds α hα).1.trans (neg_nonpos.2 (by positivity))
      have hHi : 0 ≤ ψ' α hi := (by positivity : 0 ≤ a*(κ*G)).trans (hEnds α hα).2
      have hE'' : E ∈ Icc (q'*ψ' α lo) (q'*ψ' α hi) :=
        ⟨(mul_le_mul_of_nonpos_right hq'.le hLo).trans hE'.1,
          hE'.2.trans (mul_le_mul_of_nonneg_right hq'.le hHi)⟩
      exact hAll.2.2.2.2.2 E hE'' w hw hW
    have hTrace := hUniform R (fun _ => 0) hCut hp.1 hp.2
      (hCharts false).1.measurable ((hCharts true).1.sub (hCharts false).1).measurable
      Iη hT' hT₁ hLmesh good hI hRoom hDelta hMargin hV hGoodPr hInitialSpeed hEnds hNode
    refine ⟨good,hGoodM,hGoodPr.trans ?_,?_,hTrace⟩
    · exact Real.rpow_le_rpow_of_exponent_le hM₁ (by dsimp [Dnode]; linarith)
    · intro v hv α hα
      have hα' : 0 ≤ 1-α := sub_nonneg.2 hα.2
      have hd (i : Fin (2*n+1)) : d α v i = α*X₀ true v i+(1-α)*X₀ false v i := by
        unfold d affineSpectralPosition
        simp only [Pi.sub_apply]
        ring
      refine ⟨?_,?_,?_,hPoleAt v hv α hα⟩
      · intro i j hij
        rw [hd,hd]
        exact add_le_add (mul_le_mul_of_nonneg_left (hMono v hv true hij) hα.1)
          (mul_le_mul_of_nonneg_left (hMono v hv false hij) hα')
      · intro i hi'
        have habs := abs_add_le (α*(X₀ true v i-X i)) ((1-α)*(X₀ false v i-Y i))
        have hval : d α v i-ψ' α i = α*(X₀ true v i-X i)+(1-α)*(X₀ false v i-Y i) := by
          rw [hd]
          unfold ψ' affineSpectralPosition
          ring
        rw [hval]
        refine habs.trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg hα.1,abs_of_nonneg hα']
        have h := add_le_add (mul_le_mul_of_nonneg_left (hMatch v hv true i hi') hα.1)
          (mul_le_mul_of_nonneg_left (hMatch v hv false i hi') hα')
        exact h.trans (by
          rw [show α*(κ*N^(β-1))+(1-α)*(κ*N^(β-1))=κ*N^(β-1) by ring]
          exact dysonPadded_scale_rank_error_le n hβ.le)
      · intro i
        rw [hd]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg hα.1,abs_of_nonneg hα']
        exact (add_le_add (mul_le_mul_of_nonneg_left ((hBound v hv).1 true i) hα.1)
          (mul_le_mul_of_nonneg_left ((hBound v hv).1 false i) hα')).trans_eq (by ring)

/-- The original padded trace statement follows by forgetting the native chart. -/
theorem exists_eventually_lsy_padded_originalTrace
    {δ A σ τ q D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hσ : 0 < σ) (hσ₁ : σ < 1/4) (hτ : 0 < τ)
    (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (kHeight : ℕ) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    let C := max (A/Real.pi) (1/Real.pi)
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    let Cghost := max (A+3) 5
    let q' := (q+1)/2
    let rCut := min (1/4 : ℝ) ((1-q')*a/4)
    ∃ B₁ B₂ W U B V : ℝ,
      0 < a ∧ 0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
      0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
      RegularAt u 0 G g 10 A → ((n+1:ℕ):ℝ)^δ*g ≤ (t₀:ℝ) →
      (t₀:ℝ) ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ (ix iy : Fin (n+1)), iy.val = n/2 → freeClassicalLocation u (t₀:ℝ) ix = 0 →
        freeDensity u t₀ 0 = semicircleDensity 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let p := if Even (n+1) then (1:ℝ) else 1/2
      let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
      let outer := 2*N^(Cghost+200)
      let gap := N^5
      let Iη := Icc (M^(σ-1)) (M^kHeight)
      ∃ lo hi : Fin (2*n+1), ∃ X Y : ℝ → ℝ,
        lo < hi ∧ dysonPaddedMiddle n ∈ Icc lo hi ∧
        Continuous X ∧ Continuous Y ∧ X (dysonPaddedMiddle n:ℝ) = 0 ∧ Y (dysonPaddedMiddle n:ℝ) = 0 ∧
        (∀ α ∈ Icc (0:ℝ) 1,
          let ψ := affineSpectralPosition Y (fun x => X x-Y x) α
          ψ lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ hi ∧
          Continuous ψ ∧ StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) ∧
          (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |ψ x| ≤ κ*G/16) ∧
          (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), ∀ y ∈ Icc (lo:ℝ) (hi:ℝ),
            |ψ x-ψ y| ≤ (L/M)*|x-y|) ∧
          deriv ψ (dysonPaddedMiddle n:ℝ) = (M*semicircleDensity 0)⁻¹ ∧
          ∀ x ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
            DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc (l/M) (L/M) ∧
            |deriv (deriv ψ) x| ≤ B₁/(M^2*(κ*(t₀:ℝ))) ∧
            |deriv (deriv (deriv ψ)) x| ≤ B₂/(M^3*(κ*(t₀:ℝ))^2)) ∧
        ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
        ∀ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
        ∀ T : ℝ, 0 ≤ T → T ≤ N^(-τ)*(t₀:ℝ) →
          let X₀ := DysonPaddedPairWindow.normalizedStartPair
            (center:=center) (outer:=outer) (gap:=gap) (d:=dysonPaddedMatrixStarts) (fun _ => 0)
          let ψ := fun α => affineSpectralPosition Y (fun x => X x-Y x) α
          let d (α : ℝ) ω := affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α
          let μ ω α := interpolationReferenceMeasure p lo hi (ψ α) (d α ω)
          ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
            MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-D) ∧
            (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1,
              Monotone (d α ω) ∧
              (∀ i ∈ Icc lo hi, |d α ω i-ψ α i| ≤ M^(σ/2-1)) ∧
              (∀ i, |d α ω i| ≤ 4*M^(Cghost+200)) ∧
              lsyPaddedLocalPoleBounds (μ ω α) (Icc (q*ψ α lo) (q*ψ α hi))
                (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ E ∈ Icc (q*ψ α lo) (q*ψ α hi), ∃ η ∈ Iη,
              let z := (E:ℂ)+(η:ℂ)*Complex.I
              W*M^σ/(M*η) <
                ‖stieltjesVector (R.normalizedTraceTrack (fun _ => 0) ω α s) z-
                  freeSpectralMeasureStieltjes (μ ω α) s z‖} ≤ M^(-D) := by
  intro c C a l L Cghost q' rCut
  obtain ⟨B₁,B₂,W,U,B,V,ha,hl,hL,hB₁,hB₂,hW,hU,hB,hV,hTrace⟩ :=
    exists_eventually_lsy_padded_originalTrace_and_nativeChart hδ hA hσ hσ₁ hτ hq hq₁ hD kHeight
  refine ⟨B₁,B₂,W,U,B,V,ha,hl,hL,hB₁,hB₂,hW,hU,hB,hV,hTrace.mono ?_⟩
  intro n hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
    center N M κ p P outer gap Iη
  obtain ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,_,hActual⟩ :=
    hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
  exact ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,hActual⟩

end LevyProbe
