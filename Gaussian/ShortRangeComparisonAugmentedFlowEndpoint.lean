module

public import Gaussian.ShortRangeComparisonNativeEndpoint
public import Gaussian.ShortRangeComparisonAugmentedCarrier
public import Gaussian.ShortRangeComparisonNativeGoodWindow
public import Gaussian.ShortRangeComparisonLabelNormalization

/-! The pointwise comparison on the full native shortened flow. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace LevyProbe

universe u

/-- The selected shortened path has the pointwise cutoff
profile on every fixed interpolation section, with one event for the
whole endpoint window on that section. The comparison is an estimate
on the kernel of the full selected flow. -/
theorem exists_eventually_shortRangeComparison_augmented_flow_endpoint
    {ω₁ ωℓ ωA ε₂ εB η ρlo ρhi floor cap rigidWide rigidFlat : ℝ}
    (hω₁ : 0 < ω₁) (hℓ : ω₁+3*η < ωℓ) (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1)
    (hε₂ : 0 < ε₂) (hε₂₀ : ω₁-ε₂ ≥ 9*ω₁/10) (hη : 0 < η) (hη₀ : η < 3*ω₁/5)
    (hη₁ : 2*η ≤ 1) (hηPower : 17*η ≤ ε₂/4) (hDecay : 2*ε₂ ≤ min (ω₁/5) (4*(ωℓ-ω₁)))
    (hB : 0 < εB) (hρlo : 0 < ρlo) (hρhi : 0 < ρhi) (hFloor : 0 < floor) (hCap : 0 < cap)
    (hRigidWide : 0 ≤ rigidWide) (hRigidFlat : 0 ≤ rigidFlat) (D : ℝ) :
    ∃ Kerror > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let core := ⌊N^ωA⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      let q := ENNReal.ofReal (N^(-(D+4)))
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m) (rank : Fin n → ℝ≥0 → Ω → ℝ)
        (_hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
        (_hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
          (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
        (_hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
          (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
        {T : ℝ≥0} (_hT : 2*t₁ ≤ (T:ℝ))
        (left right center : Fin n) (_hCenter : center.val = (n-1)/2) (outerLeft outerRight : ℕ)
        (_hMaskLeft : left.val ≤ center.val-core) (_hMaskRight : center.val+core ≤ right.val)
        (_hOuterL : outerLeft+ell ≤ left.val) (_hOuterR : right.val+ell ≤ outerRight) (_hOuterN : outerRight < n)
        {ρ : ℝ≥0} (_hDensityLo : ρlo ≤ (ρ:ℝ)) (_hDensityHi : (ρ:ℝ) ≤ ρhi),
        let J := shortRangeIndexNeighbors (n:=n) left.val right.val ell
        let ℱ := dysonAugmentedFiltration P m hm
        ∀ (initial : Ω → Fin n → ℝ) (C X F : Ω → DysonWindowPath n T) (_hX : Measurable X) (_hF : Measurable F)
          (reference : ℝ → Ω → Fin n → ℝ) (good : Set Ω),
          MeasurableSet good → P goodᶜ ≤ q →
          (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
            restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w))) →
          (∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i,
            C ω t i = Real.sqrt (2*N⁻¹)*rank i t.val.toNNReal ω) →
          (∀ᵐ ω ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeMaskedDysonRepulsion J N)
              (initial ω) (C ω+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F ω)) (X ω) ∧
              ∀ t, StrictMono (X ω t)) →
          let position (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X ω) t
          let force (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F ω) t
          let r (t : ℝ) (ω : Ω) := shortRangeAnchoredDrift J N (position t ω) (force t ω) 0
          let mesh := (N*(ρ:ℝ))⁻¹
          let cutoff := Real.toNNReal (N^ωℓ*mesh)
          let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell N⁻¹ (X ω))
          let ζ (i a : Fin n) := N⁻¹*truncatedCauchyLabelDensity (Real.toNNReal t₁) ρ cutoff
            (((i.val:ℝ)-(a.val:ℝ))/N)
          (∀ ω ∈ good, ShortRangeComparisonNativeGood (X ω) (fun t => r t ω) (fun t => force t ω)
            (fun t => reference t ω) left right center outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat) →
          ∃ event : Set Ω, MeasurableSet event ∧ event ⊆ good ∧ P eventᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
            ∀ ω ∈ event, ∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth →
            ∀ i : Fin n, Nat.dist i.val a.val ≤ ell/10 → ∀ u ∈ Icc (t₁-t₂) (t₁+t₂),
              |U ω 0 u i a-ζ i a| ≤ Kerror*N^(-ε₂/4)/(N*t₁) := by
  obtain ⟨Kerror,hKerror,hSolve⟩ := exists_eventually_shortRangeComparison_native_endpoint
    hω₁ hℓ hA hA₁ hε₂ hε₂₀ hη hη₀ hη₁ hηPower hDecay hB hρlo hρhi hFloor hCap hRigidWide hRigidFlat D
  refine ⟨Kerror,hKerror,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hSolve] with n hn hSolve
  intro N ell core sourceWidth t₁ t₂ q Ω inst P instP m hm rank hRank hLaw hFresh T hT
    left right center hCenter outerLeft outerRight hMaskLeft hMaskRight hOuterL hOuterR hOuterN ρ hLo hHi
    J ℱ initial C X F hX hF reference good hGood hGoodP hXP hSignal hSol position force r mesh cutoff U ζ hInput
  have hn₀ : 0 < n := by omega
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn₀
  have hN : 1 < N := by unfold N; exact_mod_cast (show 1 < n by omega)
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hρ : 0 < ρ := hρlo.trans_le hLo
  let b := Real.toNNReal (2*t₁)
  have hb : (b:ℝ) = 2*t₁ := Real.coe_toNNReal _ (by positivity)
  have hbT : b ≤ T := NNReal.coe_le_coe.mp (by rw [hb]; exact hT)
  have hT₂ : t₂ ≤ t₁ := mul_le_of_le_one_left ht₁.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN.le (neg_nonpos.mpr hε₂.le))
  let h := NNReal.coe_le_coe.mpr hbT
  let Xb (ω : Ω) := restrictDysonWindowPath h (X ω)
  let Fb (ω : Ω) := restrictDysonWindowPath h (F ω)
  let pos (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (Xb ω) t
  let f (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (Fb ω) t
  let rb (t : ℝ) (ω : Ω) := shortRangeAnchoredDrift J N (pos t ω) (f t ω) 0
  obtain ⟨hXb,_,_,hDrift,hAdapt,_,hAE⟩ := shortRangeComparison_augmented_carrier_data hbT ℱ rank
    left.val right.val ell initial C X F hX hF hXP hSignal hSol
  have hPathAE : ∀ᵐ ω ∂P, Xb ω ∈ shortRangeDistinctParticlePaths n 0 b := hAE.mono fun w hw => hw.1
  obtain ⟨clean,hClean,hCleanSub,hCleanP,hCleanEq⟩ := exists_measurable_subset_with_ae_predicate P good hGood hAE
  have hInputB (ω : Ω) (hw : ω ∈ clean) : ShortRangeComparisonNativeGood (Xb ω) (fun t => rb t ω)
      (fun t => f t ω) (fun t => reference t ω) left right center outerLeft outerRight
        ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat := by
    have hPos (t : ℝ) (ht : t ∈ Icc (0:ℝ) (b:ℝ)) : pos t ω = position t ω := by
      rw [show pos t ω = Xb ω ⟨t,ht⟩ from extendDysonWindowPath_of_mem _ _ ht,
        show position t ω = X ω ⟨t,Icc_subset_Icc_right h ht⟩ from
          extendDysonWindowPath_of_mem _ _ (Icc_subset_Icc_right h ht)]
      rfl
    have hForce (t : ℝ) (ht : t ∈ Icc (0:ℝ) (b:ℝ)) : f t ω = force t ω := by
      rw [show f t ω = Fb ω ⟨t,ht⟩ from extendDysonWindowPath_of_mem _ _ ht,
        show force t ω = F ω ⟨t,Icc_subset_Icc_right h ht⟩ from
          extendDysonWindowPath_of_mem _ _ (Icc_subset_Icc_right h ht)]
      rfl
    exact (hInput ω (hCleanSub hw)).restrict hbT
      (fun t ht => by unfold rb r; rw [hPos t ht,hForce t ht]) hForce
  obtain ⟨event,hEvent,hSub,hProb,hEndpoint⟩ := hSolve m hm rank hRank hLaw hFresh hb Xb hXb rb f
    reference hDrift hAdapt hPathAE left right center hCenter outerLeft outerRight
    hMaskLeft hMaskRight hOuterL hOuterR hOuterN hLo hHi clean hClean (hCleanP.trans hGoodP) hInputB
    (fun ω hw => (hCleanEq ω hw).2.2)
  refine ⟨event,hEvent,hSub.trans hCleanSub,hProb,?_⟩
  intro ω hw a ha i hi u hu
  have hB' : u ∈ Icc (0:ℝ) (b:ℝ) := ⟨(sub_nonneg.mpr hT₂).trans hu.1,by rw [hb]; linarith only [hu.2,hT₂]⟩
  rw [show U ω 0 u i a = shortRangeRatePathKernel
      (shortRangeParticleRatePath left.val right.val ell N⁻¹ (Xb ω)) 0 u i a from
    shortRange_selected_kernel_eq_analysis_window hbT (X ω) (hInput ω (hCleanSub (hSub hw))).distinct
      left.val right.val ell (inv_nonneg.mpr hN₀.le) ⟨le_rfl,hB'.1.trans hB'.2⟩ hB' i a]
  have hRef := shortRangeComparison_label_normalization (time := Real.toNNReal t₁) (cutoff := cutoff)
    (-(center.val:ℝ)*mesh) i a hρ
  unfold ζ
  rw [← hRef]
  exact hEndpoint ω hw a ha i hi u hu

end LevyProbe
