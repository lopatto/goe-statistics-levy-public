module

public import Gaussian.ShortRangeComparisonNativeGood
public import Gaussian.ShortRangeComparisonNativePhysicalClock
public import Gaussian.ShortRangeComparisonNativeExterior
public import Gaussian.ShortRangeComparisonNativeEnergyInputs
public import Gaussian.ShortRangeComparisonNativeLongObservation
public import Gaussian.ShortRangeComparisonAugmentedNoise
public import Gaussian.ShortRangeComparisonNativeAverageBudget
public import Gaussian.ShortRangeComparisonNormalizedAverageEvent
public import Gaussian.ShortRangeComparisonEndpointGuards
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The native comparison average for all eligible source and observation labels. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace LevyProbe

universe u

/-- The long time average and final-row inputs for the actual
shortened kernel on the original common Brownian carrier. The stated
probability is for one pair of labels, uniformly in the real time
integral. The directed tail and chart inputs are samplewise, so the
same exceptional event is used for every source. -/
theorem exists_eventually_shortRangeComparison_native_averages
    {ω₁ ωℓ ωA ε₂ εB η ρlo ρhi floor cap rigidWide rigidFlat : ℝ}
    (hω₁ : 0 < ω₁) (hℓ : ω₁+3*η < ωℓ) (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1)
    (hε₂ : 0 < ε₂) (hε₂₀ : ω₁-ε₂ ≥ 9*ω₁/10) (hη : 0 < η) (hη₀ : η < 3*ω₁/5)
    (hη₁ : 2*η ≤ 1) (hηlate : 3*η < ε₂/2) (hB : 0 < εB)
    (hρlo : 0 < ρlo) (hρhi : 0 < ρhi) (hFloor : 0 < floor) (hCap : 0 < cap)
    (hRigidWide : 0 ≤ rigidWide) (hRigidFlat : 0 ≤ rigidFlat) (D : ℝ) :
    ∃ Kaverage > 0, ∃ peakConstant > 0, ∃ tailConstant > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let G := N^η
      let ell := ⌊N^ωℓ⌋₊
      let coreRadius := ⌊N^ωA⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let s₀ := N^(3*ω₁/5-1)
      let first := N^(9*ω₁/10-1)
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      let q := ENNReal.ofReal (N^(-D))
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m) (rank : Fin n → ℝ≥0 → Ω → ℝ)
        (_hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
        (_hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
          (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
        (_hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
          (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
        {b : ℝ≥0} (_hb : (b:ℝ) = 2*t₁)
        (path : Ω → DysonWindowPath n b) (_hPath : Measurable path)
        (r force reference : ℝ → Ω → Fin n → ℝ)
        (_hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
        (_hPrefix : ∀ (t : ℝ≥0) (ht : t ≤ b), Measurable[dysonAugmentedFiltration P m hm t]
          (fun ω => restrictDysonWindowPath (NNReal.coe_le_coe.mpr ht) (path ω)))
        (_hPathAE : ∀ᵐ ω ∂P, path ω ∈ shortRangeDistinctParticlePaths n 0 b)
        (left right center : Fin n) (_hCenter : center.val = (n-1)/2) (outerLeft outerRight : ℕ)
        (_hMaskLeft : left.val ≤ center.val-coreRadius) (_hMaskRight : center.val+coreRadius ≤ right.val)
        (_hOuterL : outerLeft+ell ≤ left.val) (_hOuterR : right.val+ell ≤ outerRight) (_hOuterN : outerRight < n)
        {ρ : ℝ≥0} (_hDensityLo : ρlo ≤ (ρ:ℝ)) (_hDensityHi : (ρ:ℝ) ≤ ρhi)
        (good : Set Ω) (_hGood : MeasurableSet good) (_hGoodP : P goodᶜ ≤ q),
        let Q := P
        let mesh := (N*(ρ:ℝ))⁻¹
        let cutoff := Real.toNNReal (N^ωℓ*mesh)
        let origin := -(center.val:ℝ)*mesh
        let position (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (path ω) t
        let σ := Real.sqrt (2*N⁻¹)
        let U (ω : Ω) := shortRangeRatePathKernel
          (shortRangeParticleRatePath left.val right.val ell N⁻¹ (path ω))
        let ζ (t : ℝ) (i a : Fin n) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) ρ cutoff
          (flatParticleGrid origin mesh i-flatParticleGrid origin mesh a)
        let power := (first/t₁)^2+(N*t₁/(ell:ℝ))^4+(t₁/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)
        (∀ ω ∈ good, ShortRangeComparisonNativeGood (path ω) (fun t => r t ω) (fun t => force t ω)
          (fun t => reference t ω) left right center outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat) →
        (∀ ω ∈ good, ∀ u t : ℝ≥0, u ≤ t → t ≤ b → ∀ i,
          position t ω i-position u ω i = σ*(rank i t ω-rank i u ω)+(∫ v in (u:ℝ)..t, r v ω i)) →
        (∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth →
          (∀ i : Fin n, Nat.dist i.val a.val ≤ ell/5 → Q (good ∩ {ω |
            (9*(Kaverage*G^9)^2/(N*t₁)^2)*power <
              (∫ t in (t₁/2)..(2*t₁), (U ω 0 t i a-ζ t i a)^2)/(2*t₁-t₁/2)}) ≤ q+q/(2:ℝ≥0∞)⁻¹) ∧
          (∀ ω ∈ good, ∀ t ∈ Icc (t₁/2) (2*t₁), ∀ j, U ω 0 t j a ≤ peakConstant*G^2/(N*t))) ∧
        (∀ ω ∈ good, ∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth →
          ∀ i : Fin n, Nat.dist i.val a.val ≤ ell/10 → ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), ∀ u ∈ Icc (T-2*t₂) (T-t₂),
          (∀ j, U ω u T i j ≤ peakConstant*G^2/(N*(T-u))) ∧
          (∀ j, G^3*(N*(T-u)) < (Nat.dist i.val j.val:ℝ) →
            U ω u T i j ≤ tailConstant*(N*(T-u))/(Nat.dist i.val j.val:ℝ)^2)) := by
  let v := shortRangeComparisonClockExponent ω₁ ε₂
  have hℓ₀ : 0 < ωℓ := by linarith only [hω₁,hℓ,hη]
  have hℓ₁ : ω₁ < ωℓ := by linarith only [hℓ,hη]
  have hℓA : ωℓ < ωA := by linarith only [hA,hη]
  have hℓ₂ : ωℓ < 1 := hℓA.trans hA₁
  have hε₂₁ : ε₂ < ω₁ := by linarith only [hω₁,hε₂₀]
  have hClockBand (k : Fin 3) : v k ∈ Icc (9*ω₁/10) ω₁ := by
    fin_cases k
    · change 9*ω₁/10 ∈ Icc (9*ω₁/10) ω₁
      exact ⟨le_rfl,by linarith only [hω₁]⟩
    · change ω₁ ∈ Icc (9*ω₁/10) ω₁
      exact ⟨by linarith only [hω₁],le_rfl⟩
    · change ω₁-ε₂ ∈ Icc (9*ω₁/10) ω₁
      exact ⟨hε₂₀,sub_le_self _ hε₂.le⟩
  have hExponents (k : Fin 3) : 0 < v k ∧ η ≤ v k ∧ v k+3*η < ωℓ := by
    have hLower := (hClockBand k).1
    have hUpper := (hClockBand k).2
    exact ⟨by linarith only [hLower,hω₁],by linarith only [hLower,hη₀,hω₁],by linarith only [hUpper,hℓ]⟩
  obtain ⟨P₀,hP₀,T₀,hT₀,hProfiles⟩ := exists_eventually_shortRange_native_cutoff_profiles v hη hℓ₂.le
    hFloor hCap hRigidWide hExponents
  obtain ⟨Ktail,hKtail,hExterior⟩ := exists_eventually_shortRangeComparison_native_exterior
    (exponent := 4) hρlo hη (by norm_num)
  obtain ⟨Kmean,hKmean,Kc,hKc,Ke,hKe,hEnergy⟩ := exists_shortRangeComparison_native_energy_inputs
    hρlo hρhi hCap hP₀.le hη hη₁ hKtail (show (4:ℝ) ≤ 4 from le_rfl)
  obtain ⟨Kmass,hKmass,Kprofile,hKprofile,hLongData⟩ := exists_shortRangeComparison_native_long_observation
    hρlo hρhi.le hRigidFlat hP₀.le hT₀.le hη
  obtain ⟨Knoise,hKnoise,hNoise⟩ := exists_eventually_shortRangeComparison_augmented_noise hρlo hρhi.le hP₀.le hη D
  let Kw := rigidFlat+ρlo⁻¹
  let Klog := 1+(2+1/η)/Real.log 2
  let Ks := 16*Klog^2*(ρlo⁻¹+2*rigidFlat)^2
  let Kd := 2*Kc*(Real.sqrt (Kw/(min 1 ρlo))/(min 1 ρlo))
  let KA := 1+7*(Kmean+Ke+Kd+Knoise)+Ks+Kmass+2*Kprofile
  have hKw : 0 ≤ Kw := by unfold Kw; positivity
  have hKs : 0 ≤ Ks := by unfold Ks; positivity
  have hKd : 0 ≤ Kd := by unfold Kd; positivity
  have hKA : 0 < KA := by unfold KA; positivity
  refine ⟨KA,hKA,P₀,hP₀,T₀,hT₀,?_⟩
  have hRankWindows := eventually_shortRangeComparison_native_rank_windows hℓ₀ hη hB hA hA₁
  have hClock := eventually_shortRangeComparison_native_physical_clock hω₁ hℓ₁ hℓ₂ hη hη₀ hρlo hρhi hRigidFlat
  have hSeparation := eventually_shortRangeComparison_exterior_scale_geometry hℓ₀.le hη hB hA
    (show 0 ≤ rigidFlat*ρhi by positivity)
  have hGuards := eventually_shortRangeComparison_endpoint_guards hε₂ hε₂₁ hℓ₁ hη.le hηlate
  have hWindows := eventually_all.mpr (fun k => eventually_shortRangeDuhamel_native_window
    (δ := η) (timeLo := 1/2) (timeHi := 2) (meshLo := 1) (rigidC := 0) (rateC := 1)
    (hExponents k).1 hη (hExponents k).2.2 hℓ₂.le (hExponents k).2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 0)
  filter_upwards [hProfiles,hExterior,hNoise,hRankWindows,hClock,hSeparation,hGuards,hWindows] with n hProfiles
    hExterior hNoise hRankWindows hClock hSeparation hGuards hWindows
  intro N G ell coreRadius sourceWidth s₀ first t₁ t₂ q Ω inst P instP m hm rank hRank hLaw hFresh
    b hb path hPath r force reference hParticle hPrefix hPathAE left right center hCenter outerLeft outerRight
    hMaskLeft hMaskRight hOuterL hOuterR hOuterN ρ hLo hHi good hGood hGoodP Q mesh cutoff origin position σ U ζ power
    hInput hEq
  obtain ⟨hN,hG,hSize,hMesh,hCut,hCut₁,hMicroρ,hMeshLo,hMeshHi,hCutLo,hCutHi,h₀,hMic,h₀Count,h₀₁,hEarly,
    ht₁Upper,ht₁Count,hRoom,hδ₀,hδR,hCutoffT,hClockT,hClock₀,hExp₀,hAge,hLong⟩ := hClock hLo hHi
  obtain ⟨hn,hEll,hNash,hBlock,hGrid,hCoreN,hCenterGeometry⟩ := hRankWindows
  obtain ⟨hCenterL,hCenterR,hObsGeometry⟩ := hCenterGeometry center hCenter
  obtain ⟨_,hHalf,hSpeed,hSep,hSourceSpeed,hGap⟩ := hSeparation
  obtain ⟨hLateSize,_,_⟩ := hGuards
  obtain ⟨hE₀,hE₁,hE₂,hExterior⟩ := hExterior
  let δ := rigidFlat*G/N
  let speed := ⌊N^(ωℓ+η)⌋₊
  let nearby := ⌊N^(ωℓ+2*η)⌋₊
  let focus := sourceWidth+ell/5
  let inner := focus+2*speed
  let nash := inner+2*speed
  let core := Finset.univ.filter (fun i : Fin n => i.val ∈ Icc (center.val-coreRadius) (center.val+coreRadius))
  let hDensity : 0 < ρ := hρlo.trans_le hLo
  change 16 ≤ ell at hEll
  change sourceWidth+ell/5+ell/2 ≤ coreRadius at hBlock
  change sourceWidth+ell/8 ≤ coreRadius at hGrid
  change coreRadius+ell ≤ n/8 at hCoreN
  change coreRadius+ell ≤ center.val at hCenterL
  change center.val+(coreRadius+ell) < n at hCenterR
  have hCoreL : coreRadius ≤ center.val := (Nat.le_add_right _ _).trans hCenterL
  have hCoreR : center.val+coreRadius < n := by omega
  have hCoreHaloR : center.val+coreRadius+ell < n := by simpa only [Nat.add_assoc] using hCenterR
  have hCoreRank : coreRadius ≤ n/8 := (Nat.le_add_right _ _).trans hCoreN
  have hEllPos : 0 < ell := (by decide : 0 < 16).trans_le hEll
  have hN₁ := hN.le
  have hN₀ := zero_lt_one.trans hN
  have hFirst := h₀.trans_le h₀₁
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have ht₁₁ : t₁ ≤ 1 := by linarith only [ht₁,ht₁Upper]
  have hB₁ : (b:ℝ) ≤ 1 := hb.le.trans ht₁Upper
  have hAgeB (s : ℝ) (hs : s ∈ Icc first (2*first)) (t : ℝ) (ht : t ∈ Icc s (b:ℝ)) :=
    hAge s hs t ⟨ht.1,ht.2.trans hb.le⟩
  have htLast (t : ℝ) (ht : t ∈ Icc first (b:ℝ)) : t ∈ Icc (0:ℝ) (b:ℝ) := ⟨hFirst.le.trans ht.1,ht.2⟩
  have hEval (ω : Ω) (t : Icc (0:ℝ) (b:ℝ)) : position t.val ω = path ω t :=
    extendDysonWindowPath_of_mem _ (path ω) t.property
  have hCenterMem (i : Fin n) (hi : i ∈ core) : Nat.dist i.val center.val ≤ coreRadius := by
    have hI : i.val ∈ Icc (center.val-coreRadius) (center.val+coreRadius) := by
      simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    have hL := hI.1
    have hR := hI.2
    unfold Nat.dist
    omega
  have hMask : left.val ≤ right.val := by omega
  have hMaskBand (i : Fin n) (hi : Nat.dist i.val center.val ≤ nash) : i ∈ Icc left right := by
    have hNear : Nat.dist i.val center.val ≤ coreRadius := hi.trans hNash
    change left.val ≤ i.val ∧ i.val ≤ right.val
    unfold Nat.dist at hNear
    omega
  have hRpow (m : ℝ) : G^3*(N*m) = N^(3*η)*(N*m) := by
    unfold G
    rw [← Real.rpow_mul_natCast hN₀.le,show η*((3:ℕ):ℝ)=3*η by push_cast; ring]
  have hCount {t : ℝ} (ht : t ≤ 2*t₁) : N*t ≤ (ell:ℝ) :=
    (mul_le_mul_of_nonneg_left ht hN₀.le).trans (by rw [← mul_assoc,mul_comm N 2]; exact hRoom)
  have hWidth {t : ℝ} (ht : t ∈ Icc first (2*first)) : t ≤ (b:ℝ) := by rw [hb]; linarith only [ht.2,hEarly,ht₁]
  have hHalfTime : first ≤ t₁/2 := by linarith only [hFirst,hEarly,ht₁]
  have hLongI (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁)) : t ∈ Icc first (b:ℝ) :=
    ⟨hHalfTime.trans ht.1,ht.2.trans hb.ge⟩
  have hSpacing (ω : Ω) (hw : ω ∈ good) (t : ℝ) (ht : t ∈ Icc first (b:ℝ)) :=
    (hInput ω hw).spacing ⟨t,htLast t ht⟩
  have hFlat (ω : Ω) (hw : ω ∈ good) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (b:ℝ))
      (i : Fin n) (hi : Nat.dist i.val center.val ≤ coreRadius+ell) :
      |position t ω i-flatParticleGrid origin mesh i| ≤ δ := by
    simpa only [hEval ω ⟨t,ht⟩] using (hInput ω hw).flatRigid ⟨t,ht⟩ i hi
  have hKer (ω : Ω) (hw : ω ∈ good) :=
    have hC := continuous_extendDysonWindowPath (NNReal.coe_nonneg b) (path ω)
    have hTail := hInput ω hw
    have hLarge : ShortRangeDirectedTailOn 0 (b:ℝ) ell center.val coreRadius speed (N^(-(4:ℝ))) (U ω) :=
      fun s t hst hLen i j hij => (hTail.largeTail s t hst hLen i j hij).trans
        (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
    have hRaw := hProfiles (path ω) hTail.distinct (fun t => position t ω) (fun t => reference t ω)
      (hEval ω) (fun i => ((continuous_apply i).comp hC).continuousOn)
      (fun t ht => by rw [hEval ω ⟨t,ht⟩]; exact hTail.order ⟨t,ht⟩)
      left right center.val focus inner nash coreRadius outerLeft outerRight le_rfl le_rfl hNash hOuterN
      hOuterL hOuterR hMaskBand
      (fun t ht i hi => by rw [hEval ω ⟨t,ht⟩]; exact hTail.wideRigid ⟨t,ht⟩ i hi)
      (fun t ht => hTail.spacing ⟨t,ht⟩) hLarge hTail.smallTail
    shortRangeComparison_native_kernel_windows (η := η) (peak := P₀) (tail := T₀) (focus := focus)
      center (U ω) hN hε₂ hLateSize hEarly ht₁Upper hRoom
      (fun s t ht => hRaw.1 s t (by rw [hb]; exact ht))
      (fun k s t ht => hRaw.2 k s t (by rw [hb]; exact ht))
  have hSource (a : Fin n) (ha : Nat.dist a.val center.val ≤ sourceWidth) : Nat.dist a.val center.val ≤ focus := by
    unfold focus
    omega
  have hSrcCore : sourceWidth ≤ coreRadius := (Nat.le_add_right _ _).trans hGrid
  have hCutEq : (cutoff:ℝ) = N^ωℓ*mesh := Real.coe_toNNReal _ (by positivity)
  have hGap' : δ+G*(cutoff:ℝ) ≤ mesh*((coreRadius/8:ℕ):ℝ) := by
    rw [hCutEq]
    refine hGap hMesh.le ?_
    calc
      δ = (rigidFlat*ρhi)*G*(ρhi⁻¹/N) := by
        calc
          _ = (rigidFlat*G)*(ρhi*ρhi⁻¹)/N := by rw [mul_inv_cancel₀ hρhi.ne',mul_one]
          _ = _ := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMeshLo (by positivity)
  have hThreshold (k : Fin 3) (m : ℝ) (hm₁ : (1/2)*N^(v k-1) ≤ m) (hm₂ : m ≤ 2*N^(v k-1)) :
      G^3*(N*m) ≤ ((ell/8:ℕ):ℝ) := by
    rw [hRpow]
    have hInv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN₁
    have h := (hWindows k).2.2.2.2 m 1 0 hm₁ hm₂ (by simpa only [one_div] using hInv)
      (by simp) (by simpa only [one_pow,div_one,one_mul] using hInv.trans hN₁)
    exact h.2.2.2.2.2.2.2.2.2
  have hTE (s : ℝ) (hs : s ∈ Icc first (2*first)) : G^3*(N*s) ≤ ((ell/8:ℕ):ℝ) := by
    apply hThreshold 0 s
    · change (1/2)*first ≤ s
      linarith only [hFirst,hs.1]
    · change s ≤ 2*first
      exact hs.2
  have hTL (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁)) : G^3*(N*t) ≤ ((ell/8:ℕ):ℝ) := by
    apply hThreshold 1 t
    · change (1/2)*t₁ ≤ t
      linarith only [ht.1]
    · change t ≤ 2*t₁
      exact ht.2
  constructor
  · intro a ha
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left.val right.val ell N⁻¹ N
      a origin mesh ρ cutoff s₀ s
    have hColumn (ω : Ω) (hw : ω ∈ good) := (hKer ω hw).1 a (hSource a ha)
    have hW (ω : Ω) (hw : ω ∈ good) (s : ℝ) (hs : s ∈ Icc first (2*first))
        (t : ℝ) (ht : t ∈ Icc s (b:ℝ)) (j : Fin n) : (p s).weight t ω j ≤ P₀*G^2/t :=
      shortRangeComparison_native_weight_le path position r left.val right.val ell a origin mesh ρ cutoff s₀ s
        ⟨hFirst.trans_le (hs.1.trans ht.1),ht.2⟩ ω j ((hColumn ω hw).1 t ⟨hs.1.trans ht.1,ht.2.trans hb.le⟩ j)
    have hOut (ω : Ω) (hw : ω ∈ good) (s : ℝ) (hs : s ∈ Icc first (2*first))
        (t : ℝ) (ht : t ∈ Icc s (b:ℝ)) :=
      have hsB : s ∈ Icc (0:ℝ) (b:ℝ) := ⟨hFirst.le.trans hs.1,hWidth hs⟩
      have htb : t ∈ Icc (0:ℝ) (b:ℝ) := ⟨hsB.1.trans ht.1,ht.2⟩
      have hOrder : Monotone (position t ω) := by
        rw [hEval ω ⟨t,htb⟩]
        exact ((hInput ω hw).order ⟨t,htb⟩).monotone
      hExterior path position r left.val right.val ell coreRadius (coreRadius/2) sourceWidth nearby (coreRadius/8) speed
        center a origin hMesh.le hMeshHi hDensity hMicroρ hCut hCut₁ h₀ hMic hsB ht
        (hCount (hsB.2.trans hb.le)) (hCount (ht.2.trans hb.le)) ω
        (by simpa only [show -(1+4+8:ℝ) = -13 by norm_num] using (hInput ω hw).largeTail)
        hMaskLeft hMaskRight hCoreL hCoreR hHalf ha hSep hSrcCore hSpeed hSourceSpeed hOrder
        hGap' (fun j hj => hFlat ω hw t htb j (by omega)) (hAgeB s hs t ht).2.2.2.2.2.2.1
    have hEnergy' (ω : Ω) (hw : ω ∈ good) :=
      have hsFirst : first ∈ Icc first (2*first) := ⟨le_rfl,by linarith only [hFirst]⟩
      have hFirstB : first ∈ Icc (0:ℝ) (b:ℝ) := ⟨hFirst.le,hWidth hsFirst⟩
      have hδAge : δ ≤ Real.pi*(ρ:ℝ)*s₀ := by
        have q := (hAgeB first hsFirst first ⟨le_rfl,hFirstB.2⟩).2.2.2.2.2.1
        simpa only [sub_self,zero_add] using q
      hEnergy hn path position r force reference left.val right.val ell coreRadius outerLeft outerRight hEllPos
        center a hCenter origin hδ₀ hδR hDensity hCut hCut₁ hLo hHi h₀ h₀₁
        (by linarith only [h₀₁,hEarly,ht₁,ht₁Upper]) h₀Count hMic (by rw [hb]; linarith only [hEarly,ht₁])
        (hCount (hFirstB.2.trans hb.le)) hClock₀ hExp₀ hCoreL hCoreHaloR hCoreRank
        hMaskLeft hMaskRight hMask hOuterL hOuterR ω (hInput ω hw).distinct (hEval ω)
        hCutLo hCutHi hE₁ hE₂
        (fun t ht => by rw [hEval ω ⟨t,htLast t ht⟩]; exact (hInput ω hw).order ⟨t,htLast t ht⟩)
        (fun t ht => hFlat ω hw t (htLast t ht))
        (fun t ht j hj => by rw [hEval ω ⟨t,htLast t ht⟩]; exact (hInput ω hw).outerRigid ⟨t,htLast t ht⟩ j hj)
        (fun t ht j k hj hk => (hSpacing ω hw t ht j k hj hk).1)
        (fun t ht j => by rw [hEval ω ⟨t,htLast t ht⟩]; exact (hInput ω hw).drift ⟨t,htLast t ht⟩ j)
        (fun t ht j hj => (hInput ω hw).forceCore ⟨t,htLast t ht⟩ j (by
          simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hj))
        (fun t ht j _ => (hInput ω hw).forceBound ⟨t,htLast t ht⟩ j) hδAge
        (fun s hs t ht => ⟨(hAgeB s hs t ht).2.2.2.1,(hAgeB s hs t ht).2.2.2.2.2.2.1⟩)
        ((hColumn ω hw).1 first ⟨le_rfl,hFirstB.2.trans hb.le⟩) (hW ω hw)
        (fun s hs t ht => ⟨fun j hj => (hOut ω hw s hs t ht).1 j (by
          simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hj),
          fun j hj => (hOut ω hw s hs t ht).2 j (by
            simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hj)⟩)
    have hNoise' (s : ℝ) (hs : s ∈ Icc first (2*first)) := hNoise m hm rank hRank hLaw hFresh hB₁
      path hPath r hParticle hPrefix hPathAE left.val right.val ell a origin hDensity hCut hLo hHi h₀ h₀₁ hMic hs
      (hWidth hs) good hGood core (fun ω hw => (hInput ω hw).distinct)
      (fun ω hw i => ((hInput ω hw).driftContinuous i).mono (Icc_subset_Icc_left (hFirst.le.trans hs.1))) hEq
      (fun t ht => ⟨(hAgeB s hs t ht).2.2.2.2.1,(hAgeB s hs t ht).2.2.2.2.2.2.1⟩)
      (fun ω hw => hW ω hw s hs)
      (fun ω hw t ht j hj => (hFlat ω hw t (htLast t ⟨hs.1.trans ht.1,ht.2⟩) j
        ((hCenterMem j hj).trans (Nat.le_add_right _ _))).trans (hAgeB s hs t ht).2.2.2.2.2.1)
      (fun ω hw t ht j hj => ((hOut ω hw s hs t ht).1 j (by
        simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hj)).2.1.trans hE₁)
    constructor
    · intro i hi
      obtain ⟨hFocus,hObsBlock⟩ := shortRangeComparison_native_observer_block center a i ha hi hBlock
      obtain ⟨hObsL,hObsR⟩ := hObsGeometry i hFocus
      have hBlockRigid (ω : Ω) (hw : ω ∈ good) (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁))
          (j : Fin n) (hj : j ∈ shortRangeIndexBlock i (ell/2)) :=
        hFlat ω hw t (htLast t (hLongI t ht)) j ((hObsBlock j hj).trans (Nat.le_add_right _ _))
      have hLongData' (ω : Ω) (hw : ω ∈ good) (s : ℝ) (hs : s ∈ Icc first (2*first))
          (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁)) :=
        have hL := hLong s hs t ht
        have hAb := hAgeB s hs t ⟨hL.1,ht.2.trans hb.ge⟩
        hLongData path position r left.val right.val ell hEll i a hi origin hδ₀ hDensity hCut hLo hHi rfl
          hN₁ hSize h₀ h₀₁ (hMic.trans h₀₁) ht₁ ht₁₁ ht₁Count hs ht hL.1 hb.ge hL.2.1 hL.2.2.1 hL.2.2.2
          hClockT hAb.2.2.2.2.2.2.2 hAb.2.2.2.2.2.1 ω (hInput ω hw).distinct (hEval ω)
          le_rfl (hBlockRigid ω hw t ht) (shortRangeComparison_native_source_edge_margin hn center a hCenter ha hGrid
            hCoreRank origin hρhi hMeshLo) (hTE s hs) (hTL t ht)
          ((hColumn ω hw).1 s ⟨hs.1,(hWidth hs).trans hb.le⟩) ((hColumn ω hw).2.1 s hs)
          ((hColumn ω hw).2.2 t ht)
      let sobolev := 16*((Nat.clog 2 (ell/2+1):ℕ):ℝ)^2*(mesh+2*δ)^2
      let M := (Kmean*G^6/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)+Ke/N
      let C := Kc*G^6
      let ext := Ke/N
      let noise := Knoise*G^5/(first*Real.sqrt (N*s₀))
      let mass := Kmass*G*((N*t₁)/(ell:ℝ)+(N*t₁)⁻¹)
      let approximation := Kprofile*G^9*((2*first)/t₁)/(N*t₁)
      have hWidthN : δ+mesh ≤ Kw*G/N := by
        calc
          _ ≤ δ+ρlo⁻¹/N := add_le_add le_rfl hMeshHi
          _ ≤ δ+ρlo⁻¹*G/N := add_le_add le_rfl (div_le_div_of_nonneg_right
            (le_mul_of_one_le_right (inv_nonneg.mpr hρlo.le) hG) hN₀.le)
          _ = _ := by unfold Kw δ; simp only [div_eq_mul_inv]; ring
      have hEll₀ : 0 < (ell:ℝ) := Nat.cast_pos.mpr hEllPos
      have hSob : sobolev ≤ Ks*G^4/N^2 := shortRangeComparison_sobolev_scale (by omega : 1 ≤ n)
        (show ell/2+1 ≤ n by omega) hη hMesh.le hδ₀ (inv_nonneg.mpr hρlo.le) hRigidFlat hMeshHi le_rfl
      have hBudget := shortRangeComparison_native_average_coefficients hN₁ h₀
        (by linarith only [h₀₁,hEarly,ht₁,ht₁Upper]) hFirst (by linarith only [hEarly,ht₁,ht₁Upper])
        ht₁ (by linarith only [ht₁Upper,hFirst]) (lt_min zero_lt_one hρlo) (min_le_min le_rfl hLo)
        (add_nonneg hδ₀ hMesh.le) (show 0 ≤ C by unfold C; positivity) (show 0 ≤ ext by unfold ext; positivity)
        hG hKw hKc.le hKmean.le hKe.le hKnoise.le hKs hKmass.le hKprofile.le hWidthN
        (le_refl C) (le_refl M) (le_refl ext) (le_refl noise) hEll₀ hSob (le_refl mass) (le_refl approximation)
      have hOrder' (ω : Ω) (hw : ω ∈ good) (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁)) :
          StrictMono (position t ω) := by
        rw [hEval ω ⟨t,htLast t (hLongI t ht)⟩]
        exact (hInput ω hw).order ⟨t,htLast t (hLongI t ht)⟩
      have hPosMeas (j : Fin n) := (measurable_pi_apply j).comp (measurable_shortRangeComparison_path_evaluation path hPath)
      exact measure_good_shortRangeComparison_normalized_average_failure_le Q path hPath position r hPosMeas
        hParticle left.val right.val ell σ i a (radius := ell/2) (by omega) (by omega) hObsL hObsR origin
        hMesh hδ₀ hDensity hCut h₀ h₀₁ h₀Count (by linarith only [hEarly,ht₁]) hb.ge
        (hCount (by linarith only [ht₁] : t₁ ≤ 2*t₁)) good hGood hGoodP
        (fun ω hw => (hInput ω hw).distinct) (fun ω _ => hEval ω)
        (fun ω hw j => ((hInput ω hw).driftContinuous j).mono (Icc_subset_Icc_left hFirst.le)) hOrder' hBlockRigid
        (width := δ+mesh) (C := C) (exterior := ext) (mean := M) (noiseBound := noise) (massError := mass)
        (approximation := approximation) (K := KA*G^9)
        (add_nonneg hδ₀ hMesh.le) (show 0 ≤ C by unfold C; positivity) (show 0 ≤ ext by unfold ext; positivity)
        (show 0 < M by unfold M; positivity) (show 0 ≤ noise by unfold noise; positivity)
        (show 0 ≤ mass by unfold mass; positivity) (show 0 ≤ approximation by unfold approximation; positivity)
        hBudget.2.1 (fun ω hw => (hEnergy' ω hw).1)
        (fun s hs => by simpa only [hb] using hNoise' s hs)
        (fun ω hw s hs t ht => (hEnergy' ω hw).2 s hs t ⟨ht.1,ht.2.trans hb.ge⟩)
        (fun ω hw s hs t ht => (hLongData' ω hw s hs t ht).1) (fun ω hw s hs t ht => (hLongData' ω hw s hs t ht).2)
        hBudget.2.2.1 hBudget.2.2.2.1 hBudget.2.2.2.2.1 hBudget.2.2.2.2.2
    · intro ω hw t ht j
      exact (hColumn ω hw).1 t ⟨hHalfTime.trans ht.1,ht.2⟩ j
  · intro ω hw a ha i hi
    have hi' : Nat.dist i.val a.val ≤ ell/5 := by omega
    have hFocus := (shortRangeComparison_native_observer_block center a i ha hi' hBlock).1
    exact (hKer ω hw).2 i hFocus

end LevyProbe
