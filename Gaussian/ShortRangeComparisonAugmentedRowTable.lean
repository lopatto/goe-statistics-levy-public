module

public import Gaussian.ShortRangeComparisonNativeFourMasks
public import Gaussian.ShortRangeComparisonAugmentedFlowEndpoint
public import Gaussian.ShortRangeComparisonHomogeneousRowEvent
public import Gaussian.ShortRangeIndexMaskBridges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three homogeneous kernel row estimates on one actual augmented carrier. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1050000

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Matrix

namespace LevyProbe

universe u

/-- The actual shortened path supplies the near, intermediate, and
exterior row estimates on one Borel event for each fixed label. Each
estimate uses the same kernel, including all causal exterior restarts. -/
theorem exists_eventually_shortRangeComparison_augmented_row_table
    {ω₁ ωA εa εB εb εcut ωW qmask C A B D Dfar floor cap rigidWide rigidFlat : ℝ}
    {ρ : ℝ≥0}
    (hω₁ : 0 < ω₁) (hεa : 0 < εa) (hSmall : εa ≤ ω₁/60) (hεB : 0 < εB)
    (hωA : ω₁+3*εa < ωA) (hA₁ : ωA < 1) (hAW : ωA < ωW) (hq : 0 < qmask)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hεb : 0 ≤ εb) (hCut : εb < εcut) (hCutℓ : ω₁+εcut < ω₁+3*εa) (hSrc : ω₁+εcut ≤ ωA-εB)
    (hThreshold : 3*(min εa (ωA-(ω₁+3*εa))/256) < εcut) (hDfar : 0 ≤ Dfar)
    (hρ : 0 < (ρ:ℝ)) (hFloor : 0 < floor) (hCap : 0 < cap)
    (hRigidWide : 0 ≤ rigidWide) (hRigidFlat : 0 ≤ rigidFlat) :
    let ωℓ := ω₁+3*εa
    let ε₂ := 4*εa
    let η := min εa (ωA-ωℓ)/256
    ∃ Kerror Kmid : ℝ, 0 < Kerror ∧ 0 < Kmid ∧ ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
      (T : ℝ≥0) (k₀ K : ℕ) (center : Fin n),
      let N := (n:ℝ)
      let cut := ⌊qmask*(k₀:ℝ)⌋₊
      let core := ⌊N^ωA⌋₊
      let ell := ⌊N^ωℓ⌋₊
      let left := center.val-cut
      let right := center.val+cut
      let outerLeft := center.val-K
      let outerRight := center.val+K
      let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration P m hm
      2*N^(ω₁-1) ≤ (T:ℝ) → (T:ℝ) ≤ 10*N^ω₁/N → N^ωW ≤ (k₀:ℝ) → K ≤ center.val → center.val+K < n → cut+ell ≤ K →
      ∀ (l r : Fin n), center.val = (n-1)/2 → l.val = left → r.val = right →
      ∀ (X noise F Γ : Ω → DysonWindowPath n T) (rates : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ))
        (initial : Ω → Fin n → ℝ) (rank : Fin n → ℝ≥0 → Ω → ℝ) (good : Set Ω),
      Measurable X → Measurable[ℱ 0] Γ → Measurable[ℱ 0] rates →
      MeasurableSet good → P goodᶜ ≤ ENNReal.ofReal (N^(-(D+7))) →
      (∀ i, IsFilteredPreBrownianReal ℱ (rank i) P) →
      (∀ s t : ℝ≥0, s ≤ t → HasLaw (fun w i => rank i t w-rank i s w)
        (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P) →
      (∀ s t : ℝ≥0, s ≤ t → Indep (ℱ s)
        (MeasurableSpace.comap (fun w i => rank i t w-rank i s w) inferInstance) P) →
      (∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => rank i t w)) →
      (∀ᵐ w ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, noise w t i = Real.sqrt (2*N⁻¹)*rank i t.val.toNNReal w) →
      (∀ᵐ w ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
        (shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right ell) N)
        (initial w) (noise w+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F w)) (X w) ∧
        ∀ t, StrictMono (X w t)) →
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w))) →
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F w))) →
      (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ), Monotone (Γ w t) ∧
        (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
          |X w t i-(Γ w t i-Γ w t center)| ≤ N^η/N ∧
          |F w t i| ≤ A*Real.log N ∧ |rates w i t| ≤ B*Real.log N) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          |Γ w t i-Γ w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
          (Nat.dist i.val j.val:ℝ) ≤ N*C*|Γ w t i-Γ w t j|) ∧
        ∀ i j : Fin n, HasDerivWithinAt
          (fun s => Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) j-
            Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) i)
          (rates w i t-rates w j t) (Icc (0:ℝ) (T:ℝ)) t.val) →
      ∀ (reference : ℝ → Ω → Fin n → ℝ),
      let Xpos (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X w) t
      let exterior (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F w) t
      let J := shortRangeIndexNeighbors (n:=n) l.val r.val ell
      let particleDrift (t : ℝ) (w : Ω) := shortRangeAnchoredDrift J N (Xpos t w) (exterior t w) 0
      let L (w : Ω) := ShortRangeDirectedTailOn 0 T ell center.val core ⌊N^(ωℓ+η)⌋₊ (N^(-(13:ℝ)))
        (shortRangeRatePathKernel (shortRangeParticleRatePath l.val r.val ell N⁻¹ (X w)))
      let S (w : Ω) (j : Fin 3) :=
        let v := shortRangeComparisonClockExponent ω₁ ε₂ j
        let cutoff := ⌊N^(v+η)⌋₊
        ShortRangeDirectedTailOn 0 T cutoff center.val core ⌊N^(v+2*η)⌋₊ (N^(-(2:ℝ)))
          (shortRangeRatePathKernel (shortRangeParticleRatePath l.val r.val cutoff N⁻¹ (X w)))
      let ready (w : Ω) := ShortRangeComparisonNativeGood (X w) (fun t => particleDrift t w)
        (fun t => exterior t w) (fun t => reference t w) l r center outerLeft outerRight
        ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat
      (∀ᵐ w ∂P, w ∈ good → L w → (∀ j, S w j) → ready w) →
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      let mesh := (N*(ρ:ℝ))⁻¹
      let cutoff := Real.toNNReal (N^ωℓ*mesh)
      let U (w : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath l.val r.val ell N⁻¹ (X w))
      let profile (i a : Fin n) := N⁻¹*truncatedCauchyLabelDensity (Real.toNNReal t₁) ρ cutoff
        (((i.val:ℝ)-(a.val:ℝ))/N)
      let observed := ⌊N^(ω₁+εb)⌋₊
      let near := shortRangeIndexBlock center ⌊N^(ω₁+εcut)⌋₊
      let centerBlock := shortRangeIndexBlock center core
      near ⊆ centerBlock ∧ (near.card:ℝ) ≤ 3*N^(ω₁+εcut) ∧
      ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧ P Gᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
        ∀ w ∈ G,
          ShortRangeKernelOn (fun t => shortRangeMaskedComparisonRate J N (Xpos t w) (Xpos t w)) 0 T (U w) ∧
          ∀ i : Fin n, Nat.dist i.val center.val ≤ observed → ∀ t ∈ Icc (t₁-t₂) (t₁+t₂),
            (∀ j ∈ near, |U w 0 t i j-profile i j| ≤ Kerror*N^(-εa)/(N*t₁)) ∧
            ((∑ j ∈ centerBlock \ near, |U w 0 t i j|) ≤ Kmid*N^(-εcut)) ∧
            ∀ s ∈ Icc (0:ℝ) t, (∑ j ∈ Finset.univ \ centerBlock, |U w s t i j|) ≤ N^(-Dfar) := by
  intro ωℓ ε₂ η
  obtain ⟨hε₂,hε₂₁,hDecay,hη,hηPower,hηζ,hζℓ,hℓK,hKg,hgA,hℓ₁,hLast,hClocks⟩ :=
    shortRange_original_comparison_hierarchy hω₁ hεa hSmall hωA hA₁
  change 0 < η at hη
  change η < ω₁/4 at hηζ
  change 64*η ≤ εa at hηPower
  change ωℓ+η < (ωℓ+ωA)/2 at hℓK
  have hEarly : ω₁+3*η < ωℓ := (hClocks ω₁ ⟨by linarith only [hω₁],le_rfl⟩).2.2.2.1
  have hAnnular : ωℓ+2*η < ωA := by linarith only [hℓK]
  have hη₀ : η < 3*ω₁/5 := by linarith only [hηζ,hω₁]
  have hω₁₁ : ω₁ < 1 := by linarith only [hωA,hA₁,hεa]
  have hη₁ : 2*η ≤ 1 := by linarith only [hηζ,hω₁₁]
  have hη₂ : 17*η ≤ ε₂/4 := by unfold ε₂; linarith only [hη,hηPower]
  have hRowη : η ≤ 9*ω₁/10 := by linarith only [hηζ,hω₁]
  obtain ⟨Kerror,hKerror,hEndpoint⟩ := exists_eventually_shortRangeComparison_augmented_flow_endpoint
    hω₁ hEarly hAnnular hA₁ hε₂ hLast.1 hη hη₀ hη₁ hη₂ hDecay hεB hρ hρ hFloor hCap hRigidWide hRigidFlat (D+1)
  obtain ⟨Kmid,hKmid,hRows⟩ := exists_eventually_shortRangeComparison_homogeneous_row_event
    hω₁ hEarly hAnnular hA₁ hε₂ hLast.1 hη hRowη hεB hεb hCut hCutℓ hSrc hThreshold hFloor hCap hRigidWide
    (ρ := (ρ:ℝ)) (rigidFlat := rigidFlat) (Dfar := Dfar) (D := D)
  refine ⟨Kerror,Kmid,hKerror,hKmid,?_⟩
  have hMasks := eventually_shortRangeComparison_native_four_mask_good (D := D+5) hω₁ hεa hSmall
    hωA hA₁ hAW hq hC hA hB
  have hStrong := eventually_shortRange_native_directedEvent (D₁ := D+1) (D₂ := Dfar+1)
    hη.le hηζ hζℓ hη hℓK hKg hgA.le hAW hω₁₁ le_rfl hq hC hA hB (by linarith only [hDfar])
  have hRanks := eventually_shortRangeComparison_homogeneous_ranks hω₁ hεb hCut hCutℓ hSrc hThreshold
  have hCutPower := eventually_shortRangeConstant_le_nat_rpow qmask⁻¹ (sub_pos.mpr hAW)
  filter_upwards [eventually_ge_atTop (2:ℕ),hEndpoint,hMasks,hCutPower,hStrong,hRows,hRanks]
    with n hn hEndpoint hMasks hCutPower hStrong hRows hRanks
  intro Ω inst P instP m hm T k₀ K center N cut core ell left right outerLeft outerRight ℱ
    hTLo hTHi hWide hCenterL hCenterR hHalo l r hCenter hL hR X noise F Γ rates initial rank good hX hΓ hRates
    hGood hGoodP hRank hLaw hFresh hCont hSignal hSol hXP hFP hData reference Xpos exterior J
    particleDrift L S ready hReady t₁ t₂ mesh cutoff U profile observed near centerBlock
  have hN₀ : 0 < N := Nat.cast_pos.mpr (by omega)
  have hCoreCut : core ≤ cut := by
    apply Nat.floor_mono
    calc
      N^ωA = (qmask*qmask⁻¹)*N^ωA := by rw [mul_inv_cancel₀ hq.ne',one_mul]
      _ ≤ (qmask*N^(ωW-ωA))*N^ωA := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCutPower hq.le) (Real.rpow_nonneg hN₀.le _)
      _ = qmask*N^ωW := by rw [mul_assoc,← Real.rpow_add hN₀,sub_add_cancel]
      _ ≤ qmask*(k₀:ℝ) := mul_le_mul_of_nonneg_left hWide hq.le
  have hLeftMask : l.val ≤ center.val-core := by rw [hL]; exact Nat.sub_le_sub_left hCoreCut _
  have hRightMask : center.val+core ≤ r.val := by rw [hR]; exact Nat.add_le_add_left hCoreCut _
  have hWideL : outerLeft+ell ≤ l.val := by rw [hL]; unfold outerLeft left; omega
  have hWideR : r.val+ell ≤ outerRight := by rw [hR]; unfold outerRight right; omega
  have hOuterN : outerRight < n := hCenterR
  obtain ⟨G,hGM,hGSub,hGP,hG⟩ := hMasks P m hm T k₀ K center hTHi hWide hCenterL hCenterR hHalo l r hL hR
    X noise F Γ rates initial rank good hX hΓ hRates hGood
    (by simpa only [show D+5+2=D+7 by ring] using hGoodP) hRank hCont hSignal hSol hXP hFP hData
    particleDrift exterior reference ρ floor cap rigidWide rigidFlat hReady
  have hF : Measurable F := by
    have h := hFP T le_rfl
    have hId : (fun w => restrictDysonWindowPath (NNReal.coe_le_coe.mpr (le_rfl : T ≤ T)) (F w)) = F := by
      funext w
      ext t i
      rfl
    rw [hId] at h
    exact h.mono (ℱ.le T) le_rfl
  obtain ⟨event,hEvent,hSub,hProb,hCompare⟩ := hEndpoint (P := P) m hm rank hRank hLaw hFresh hTLo l r center hCenter
    outerLeft outerRight hLeftMask hRightMask hWideL hWideR hOuterN (ρ := ρ) le_rfl le_rfl initial noise X F hX hF reference
    G hGM (by simpa only [show D+1+4=D+5 by ring] using hGP) hXP hSignal (by simpa only [J,hL,hR] using hSol) hG
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast (one_le_two.trans hn)
  have hTail (a b : ℝ) (hab : a ≤ b) :
      ENNReal.ofReal (N^(-b)) ≤ ENNReal.ofReal (N^(-a)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hab))
  have hσ : (Real.sqrt (2*N⁻¹))^2 = 2/N := by rw [Real.sq_sqrt (by positivity),div_eq_mul_inv]
  obtain ⟨strong,hStrongM,hStrongP,hStrongRows⟩ := hStrong P m hm T k₀ K center
    hTHi hWide hCenterL hCenterR hHalo X noise F Γ rates initial rank _ good hX hΓ hRates
    (hGoodP.trans (hTail (D+1+1) (D+7) (by linarith))) hσ hRank hCont hSignal hSol hXP hFP hData
  have hLong w (hw : w ∈ strong) : ShortRangeDirectedTailOn 0 T ell center.val core ⌊N^(ωℓ+η)⌋₊
      (N^(-(Dfar+1))) (U w) := by
    unfold U
    rw [hL,hR]
    exact hStrongRows w hw
  obtain ⟨E,hEM,hES,hEP,hTable⟩ := hRows P hTLo X particleDrift exterior reference l r center hCenter
    outerLeft outerRight hLeftMask hRightMask hWideL hWideR hOuterN profile (Kerror*N^(-εa)/(N*t₁))
    G strong event hGM hStrongM hEvent (hGP.trans (hTail (D+1) (D+5) (by linarith))) hStrongP hProb hG hLong
    (by simpa only [show -(4*εa)/4 = -εa by ring] using hCompare)
  let width := ⌊N^(ω₁+εcut)⌋₊
  have hWidthCore : width ≤ core := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (hSrc.trans (sub_le_self _ hεB.le))
  have hWidthCut := hWidthCore.trans hCoreCut
  have hWidthL : width ≤ center.val := hWidthCut.trans ((by omega : cut ≤ K).trans hCenterL)
  have hWidthR : center.val+width < n :=
    (Nat.add_le_add_left (hWidthCut.trans (by omega : cut ≤ K)) _).trans_lt hCenterR
  have hCard : near.card ≤ 3*width := hRanks.2.2.2.2.2.2.2 center hWidthL hWidthR
  have hNear : near ⊆ centerBlock := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hWidthCore⟩
  have hCount : (near.card:ℝ) ≤ 3*N^(ω₁+εcut) :=
    (by exact_mod_cast hCard : (near.card:ℝ) ≤ 3*(width:ℝ)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hN₀.le _)) (by norm_num))
  refine ⟨hNear,hCount,E,hEM,fun w hw => hGSub (hES hw).1.1,hEP,?_⟩
  intro w hw
  have hwG := hG w (hES hw).1.1
  have hKernel : ShortRangeKernelOn (fun t => shortRangeIndexRate l.val r.val ell N⁻¹ (Xpos t w)) 0 T (U w) :=
    shortRangeParticleKernel_spec l.val r.val ell N⁻¹ hwG.distinct (fun t => Xpos t w)
      (fun t => extendDysonWindowPath_of_mem _ (X w) t.property)
  refine ⟨?_,(hTable w hw).2.2⟩
  simpa only [J,shortRangeMaskedComparisonRate_self_eq_indexRate] using hKernel

end LevyProbe
