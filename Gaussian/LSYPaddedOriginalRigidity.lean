module

public import Gaussian.LSYPaddedOriginalTrace
public import Gaussian.DysonPaddedTraceCap
public import Gaussian.DysonPaddedRigidityFromTrace

/-! LSY (A.8) on the same actual padded mixed reference and trajectory as (A.7). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The original arbitrary native center gives the LSY v4 rigidity
event on the actual normalized padded continuation. Its time-zero
quantile predicate and all later quantiles use the retained native parity. -/
theorem exists_eventually_lsy_padded_originalRigidity_and_nativeChart
    {δ A σ ε τ q q' D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1)
    (hD : 0 ≤ D) :
    let Cghost := max (A+3) 5
    ∃ L l B₁ B₂ W U B V a rCut : ℝ, ∃ kHeight : ℕ,
      0 < L ∧ 0 < l ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < a ∧ 0 < rCut ∧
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
          let v (α : ℝ) ω := affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α
          let μ ω α := interpolationReferenceMeasure p lo hi (ψ α) (v α ω)
          let z := R.normalizedTraceTrack (fun _ => 0)
          ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
            MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2)) ∧
            (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1,
              lsyPaddedLocalPoleBounds (μ ω α) (Icc (q'*ψ α lo) (q'*ψ α hi))
                (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V ∧
              Monotone (v α ω) ∧ (∀ i ∈ Icc lo hi, |v α ω i-ψ α i| ≤ M^(σ/2-1)) ∧
              (∀ s ∈ Icc (0:ℝ) (κ*T), Monotone (z ω α s) ∧
                ∀ i, |z ω α s i| ≤ M^(Cghost+203))) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∃ η ∈ Icc (M^(σ-1)) (M^kHeight),
              let w := (E:ℂ)+(η:ℂ)*Complex.I
              W*M^σ/(M*η) < ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖} ≤
                M^(-(D+2)) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ i : Fin (2*n+1), ∃ hμ : IsProbabilityMeasure (μ ω α), let _ := hμ
              let γ := fun s => classicalSpectralLocation
                (fun E => (freeSpectralMeasureLaw (μ ω α) s).real (Iic E)) (((i:ℝ)+p)/M)
              γ 0 ∈ Icc (q*ψ α lo) (q*ψ α hi) ∧ M^(ε-1) < |z ω α s i-γ s|} ≤ M^(-D) := by
  intro Cghost
  let a := min ((1/A)/Real.pi) (1/(2*Real.pi))/(32*max (A/Real.pi) (1/Real.pi))
  let rCut := min (1/4 : ℝ) ((1-(q'+1)/2)*a/4)
  let H := Cghost+200
  let capPower := Cghost+203
  let β := σ/2
  have hH : 3 ≤ H := by
    have h := le_max_right (A+3) (5:ℝ)
    dsimp [H,Cghost]
    linarith only [h]
  have hAcl : 0 ≤ capPower := by dsimp [capPower,H] at *; linarith only [hH]
  have hq'₀ : 0 < q' := hq.trans hqq'
  have hσ₁ : σ < 1/4 := hσe.trans_le (min_le_right _ _)
  have hβ : 0 ≤ β := (half_pos hσ).le
  have hβ₁ : β < 1/2 := (half_lt_self hσ).trans (hσ₁.trans (by norm_num))
  obtain ⟨kHeight,hk⟩ := exists_nat_gt (max (capPower+2) 4)
  have hkA : capPower+2 ≤ (kHeight:ℝ) := (le_max_left _ _).trans hk.le
  have hk₄ : 4 ≤ (kHeight:ℝ) := (le_max_right _ _).trans hk.le
  obtain ⟨B₁,B₂,W,U,B,V,ha,hl,hL,hB₁,hB₂,hW,hU,hB,hV,hTrace⟩ :=
    exists_eventually_lsy_padded_originalTrace_and_nativeChart hδ hA hσ hσ₁ hτ hq'₀ hq'
      (by positivity : 0 ≤ D+3) kHeight
  have hr : 0 < rCut := lt_min (by norm_num) (div_pos (mul_pos (by
    linarith only [hq'] : 0 < 1-(q'+1)/2) ha) (by norm_num))
  have hA8 := eventually_measureReal_dysonPadded_actualRigidity_of_localLaw
    (β:=β) (W:=W) (D:=D) (a:=a) (d:=rCut) (P:=B) (K:=2/(1/min ((1/A)/Real.pi) (1/(2*Real.pi))))
    hδ hβ hβ₁ hε hσ hσe hq hqq' hq' ha hr hl hL
    (div_pos (by norm_num) hL) hU.le hB.le hAcl hW.le kHeight hkA hk₄
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrow := ((tendsto_rpow_neg_atTop hτ).comp hCast).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  let L := 1/(min ((1/A)/Real.pi) (1/(2*Real.pi)))
  let l := 1/(max (A/Real.pi) (1/Real.pi))
  refine ⟨L,l,B₁,B₂,W,U,B,V,a,rCut,kHeight,hL,hl,hB₁,hB₂,hW,hU,hB,hV,ha,hr,?_⟩
  filter_upwards [hTrace,hA8,DysonPaddedPairWindow.eventually_normalizedTraceTrack_good_support (D+2),
    hGrow,eventually_ge_atTop (1:ℕ)] with n hTrace hA8 hSupport hGrow hn
  intro u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
    center N M κ p P outer gap
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast (by omega : 1 ≤ n+1)
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hG₁ : G ≤ 1 := hGδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le))
  have hT₀₁ : (t₀:ℝ) ≤ 1 := ht₀₂.trans (by
    have h := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hδ.le)
    exact (mul_le_of_le_one_left (sq_nonneg G) h).trans (by
      simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2))
  have hp : p ∈ Ioc (0:ℝ) 1 := by unfold p; split <;> norm_num
  obtain ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,hNativeChart,hActual⟩ :=
    hTrace u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
  refine ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,hNativeChart,?_⟩
  intro Q _ R T hT hShort X₀ ψ v μ z
  have hTsmall : T ≤ 1/4 :=
    hShort.trans ((mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hN₁) _) hT₀₁).trans hGrow)
  have hSmall : κ*T ≤ 1/4 := (mul_le_of_le_one_left hT (dysonPaddedEnergyScale_bounds n).2).trans hTsmall
  have hTime : T ≤ (t₀:ℝ) := hShort.trans
    (mul_le_of_le_one_left t₀.coe_nonneg (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.2 hτ.le)))
  obtain ⟨start,hStart,hStartP,hData,hTraceP⟩ := hActual R T hT hShort
  have hStartCap (ω : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n)
      (hω : ω ∈ start) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (i : Fin (2*n+1)) : |v α ω i| ≤ 4*M^H :=
    (hData ω hω α hα).2.2.1 i
  obtain ⟨good,hGood,hSub,hGoodP,hMotion⟩ := hSupport R (fun _ => 0) hH start hStart
    (by simpa only [show D+2+1=D+3 by ring] using hStartP) hStartCap
  have hTraceP' := hTraceP.trans (Real.rpow_le_rpow_of_exponent_le hM₁
    (by linarith : -(D+3) ≤ -(D+2)))
  refine ⟨good,hGood,hGoodP,?_,hTraceP',?_⟩
  · intro ω hω α hα
    have hD := hData ω (hSub hω) α hα
    refine ⟨hD.2.2.2,hD.1,hD.2.1,?_⟩
    intro s hs
    have hm := hMotion ω hω α hα s ⟨hs.1,hs.2.trans hSmall⟩
    have he : H+3 = capPower := by unfold H capPower; ring
    refine ⟨hm.1,fun i => ?_⟩
    change |z ω α s i| ≤ M^capPower
    rw [← he]
    exact hm.2 i
  · apply hA8 hCut hp ψ v z G g (t₀:ℝ) T hG hG₁ hg ht₀₁ ht₀₂ hT hTime (good:=good)
    · intro α hα
      have h := hChart α hα
      exact ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,fun x hx =>
        (h.2.2.2.2.1 x hx).trans (by linarith only [mul_nonneg (dysonPaddedEnergyScale_pos n).le hG.le]),fun x hx =>
        ⟨(h.2.2.2.2.2.2.2 x hx).1,(h.2.2.2.2.2.2.2 x hx).2.2.2.1⟩⟩
    · exact hGoodP
    · intro ω hω α hα
      have h := hData ω (hSub hω) α hα
      have hM₃ : 3 ≤ M := by unfold M; exact_mod_cast (by omega : 3 ≤ 2*n+1)
      have hpow : H+3 = capPower := by unfold H capPower; ring
      have hCap (i : Fin (2*n+1)) : |v α ω i| ≤ M^capPower := by
        rw [← hpow]
        exact abs_dysonPaddedTrace_le_of_displacement (x:=v α ω i) (y:=v α ω i)
          hM₃ hH (h.2.2.1 i) (by rw [sub_self,abs_zero]; positivity)
      refine ⟨h.1,h.2.1,fun i => (hCap i).trans (le_add_of_nonneg_right (sq_nonneg M)),?_,?_⟩
      · intro s hs
        have hm := hMotion ω hω α hα s ⟨hs.1,hs.2.trans hSmall⟩
        refine ⟨hm.1,fun i => ?_⟩
        have hw : |z ω α s i| ≤ M^capPower := by rw [← hpow]; exact hm.2 i
        exact hw.trans (le_add_of_nonneg_right (sq_nonneg M))
      · intro E hE w hw hW'
        have hp := h.2.2.2 E hE w hw hW'
        exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
    · exact hTraceP'

/-- Original uniform padded rigidity, with the same constants and statement. -/
theorem exists_eventually_lsy_padded_originalRigidity_uniform
    {δ A σ ε τ q q' D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1)
    (hD : 0 ≤ D) :
    let Cghost := max (A+3) 5
    ∃ L l B₁ B₂ W U B V a rCut : ℝ, ∃ kHeight : ℕ,
      0 < L ∧ 0 < l ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < a ∧ 0 < rCut ∧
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
          let v (α : ℝ) ω := affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α
          let μ ω α := interpolationReferenceMeasure p lo hi (ψ α) (v α ω)
          let z := R.normalizedTraceTrack (fun _ => 0)
          ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
            MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2)) ∧
            (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1,
              lsyPaddedLocalPoleBounds (μ ω α) (Icc (q'*ψ α lo) (q'*ψ α hi))
                (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V ∧
              Monotone (v α ω) ∧ (∀ i ∈ Icc lo hi, |v α ω i-ψ α i| ≤ M^(σ/2-1)) ∧
              (∀ s ∈ Icc (0:ℝ) (κ*T), Monotone (z ω α s) ∧
                ∀ i, |z ω α s i| ≤ M^(Cghost+203))) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∃ η ∈ Icc (M^(σ-1)) (M^kHeight),
              let w := (E:ℂ)+(η:ℂ)*Complex.I
              W*M^σ/(M*η) < ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖} ≤
                M^(-(D+2)) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ i : Fin (2*n+1), ∃ hμ : IsProbabilityMeasure (μ ω α), let _ := hμ
              let γ := fun s => classicalSpectralLocation
                (fun E => (freeSpectralMeasureLaw (μ ω α) s).real (Iic E)) (((i:ℝ)+p)/M)
              γ 0 ∈ Icc (q*ψ α lo) (q*ψ α hi) ∧ M^(ε-1) < |z ω α s i-γ s|} ≤ M^(-D) := by
  intro Cghost
  obtain ⟨L,l,B₁,B₂,W,U,B,V,a,rCut,kHeight,hL,hl,hB₁,hB₂,hW,hU,hB,hV,ha,hr,hAll⟩ :=
    exists_eventually_lsy_padded_originalRigidity_and_nativeChart hδ hA hε hσ hσe hτ hq hqq' hq' hD
  refine ⟨L,l,B₁,B₂,W,U,B,V,a,rCut,kHeight,hL,hl,hB₁,hB₂,hW,hU,hB,hV,ha,hr,hAll.mono ?_⟩
  intro n hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
    center N M κ p P outer gap
  obtain ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,_,hActual⟩ :=
    hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
  exact ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,hActual⟩

/-- The same actual padded rigidity with the constants exposed at each size. -/
theorem eventually_exists_lsy_padded_originalRigidity
    {δ A σ ε τ q q' D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hε : 0 < ε) (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hτ : 0 < τ) (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1)
    (hD : 0 ≤ D) :
    let Cghost := max (A+3) 5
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
      ∃ lo hi : Fin (2*n+1), ∃ X Y : ℝ → ℝ, ∃ L l B₁ B₂ W U B V a rCut : ℝ, ∃ kHeight : ℕ,
        lo < hi ∧ dysonPaddedMiddle n ∈ Icc lo hi ∧
        0 < L ∧ 0 < l ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < W ∧ 0 < U ∧ 0 < B ∧ 0 < V ∧ 0 < a ∧ 0 < rCut ∧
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
          let v (α : ℝ) ω := affineSpectralPosition (X₀ false ω) (X₀ true ω-X₀ false ω) α
          let μ ω α := interpolationReferenceMeasure p lo hi (ψ α) (v α ω)
          let z := R.normalizedTraceTrack (fun _ => 0)
          ∃ good : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n),
            MeasurableSet good ∧ (P.prod Q).real goodᶜ ≤ M^(-(D+2)) ∧
            (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1,
              lsyPaddedLocalPoleBounds (μ ω α) (Icc (q'*ψ α lo) (q'*ψ α hi))
                (κ*(t₀:ℝ)) (rCut*(κ*G)) L U B V ∧
              Monotone (v α ω) ∧ (∀ i ∈ Icc lo hi, |v α ω i-ψ α i| ≤ M^(σ/2-1)) ∧
              (∀ s ∈ Icc (0:ℝ) (κ*T), Monotone (z ω α s) ∧
                ∀ i, |z ω α s i| ≤ M^(Cghost+203))) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∃ η ∈ Icc (M^(σ-1)) (M^kHeight),
              let w := (E:ℂ)+(η:ℂ)*Complex.I
              W*M^σ/(M*η) < ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖} ≤
                M^(-(D+2)) ∧
            (P.prod Q).real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) (κ*T),
              ∃ i : Fin (2*n+1), ∃ hμ : IsProbabilityMeasure (μ ω α), let _ := hμ
              let γ := fun s => classicalSpectralLocation
                (fun E => (freeSpectralMeasureLaw (μ ω α) s).real (Iic E)) (((i:ℝ)+p)/M)
              γ 0 ∈ Icc (q*ψ α lo) (q*ψ α hi) ∧ M^(ε-1) < |z ω α s i-γ s|} ≤ M^(-D) := by
  intro Cghost
  obtain ⟨L,l,B₁,B₂,W,U,B,V,a,rCut,kHeight,hL,hl,hB₁,hB₂,hW,hU,hB,hV,ha,hr,hAll⟩ :=
    exists_eventually_lsy_padded_originalRigidity_uniform hδ hA hε hσ hσe hτ hq hqq' hq' hD
  filter_upwards [hAll] with n hn
  intro u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
    center N M κ p P outer gap
  obtain ⟨lo,hi,X,Y,hCut,hMid,hX,hY,hX₀,hY₀,hChart,hActual⟩ :=
    hn u G g t₀ hG hGδ hg hReg ht₀₁ ht₀₂ hDiag ix iy hIy hCenter hDensity
  exact ⟨lo,hi,X,Y,L,l,B₁,B₂,W,U,B,V,a,rCut,kHeight,hCut,hMid,hL,hl,hB₁,hB₂,hW,hU,hB,hV,ha,hr,
    hX,hY,hX₀,hY₀,hChart,hActual⟩

end LevyProbe
