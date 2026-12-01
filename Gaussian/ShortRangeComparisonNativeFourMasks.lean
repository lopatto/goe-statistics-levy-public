module

public import Gaussian.ShortRangeNativeDirectedFamily
public import Gaussian.ShortRangeComparisonNativeGood
public import Gaussian.ShortRangeComparisonNativeSupport
public import Gaussian.ShortRangeComparisonNativeHierarchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One original augmented-carrier good event for the four comparison masks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Matrix

namespace LevyProbe

universe u

/-- The original large cutoff and the three short clocks are evaluated on
the same selected augmented-carrier path. A measurable subset of their
common good event also carries the samplewise comparison frame. -/
theorem eventually_shortRangeComparison_native_four_mask_good
    {ω₁ ωA εa ωW qmask C A B D : ℝ}
    (hω₁ : 0 < ω₁) (hεa : 0 < εa) (hSmall : εa ≤ ω₁/60)
    (hωA : ω₁+3*εa < ωA) (hA₁ : ωA < 1) (hAW : ωA < ωW) (hq : 0 < qmask)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let ωℓ := ω₁+3*εa
    let ε₂ := 4*εa
    let η := min εa (ωA-ωℓ)/256
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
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
      (T:ℝ) ≤ 10*N^ω₁/N → N^ωW ≤ (k₀:ℝ) → K ≤ center.val → center.val+K < n → cut+ell ≤ K →
      ∀ (l r : Fin n), l.val = left → r.val = right →
      ∀ (X noise F Γ : Ω → DysonWindowPath n T) (rates : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ))
        (initial : Ω → Fin n → ℝ) (rank : Fin n → ℝ≥0 → Ω → ℝ) (good : Set Ω),
      Measurable X → Measurable[ℱ 0] Γ → Measurable[ℱ 0] rates →
      MeasurableSet good → P goodᶜ ≤ ENNReal.ofReal (N^(-(D+2))) →
      (∀ i, IsFilteredPreBrownianReal ℱ (rank i) P) →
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
      ∀ (particleDrift exterior reference : ℝ → Ω → Fin n → ℝ) (ρ floor cap rigidWide rigidFlat : ℝ),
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
      ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧ P Gᶜ ≤ ENNReal.ofReal (N^(-D)) ∧
        ∀ w ∈ G, ready w := by
  intro ωℓ ε₂ η
  let ζ := ω₁/4
  let vClock := shortRangeComparisonClockExponent ω₁ ε₂
  let v : Option (Fin 3) → ℝ := fun k => k.elim ωℓ (fun j => vClock j+η)
  let leakage : Option (Fin 3) → ℝ := fun k => k.elim 13 (fun _ => 2)
  obtain ⟨hε₂,hε₂₁,_,hη,_,hηζ,hζℓ,hℓK,hKg,hgA,hℓ₁,hLast,hDays⟩ :=
    shortRange_original_comparison_hierarchy hω₁ hεa hSmall hωA hA₁
  have hClockBand (j : Fin 3) : vClock j ∈ Icc (9*ω₁/10) ω₁ := by
    fin_cases j
    · change 9*ω₁/10 ∈ Icc (9*ω₁/10) ω₁
      exact ⟨le_rfl,by linarith only [hω₁]⟩
    · change ω₁ ∈ Icc (9*ω₁/10) ω₁
      exact ⟨by linarith only [hω₁],le_rfl⟩
    · change ω₁-ε₂ ∈ Icc (9*ω₁/10) ω₁
      exact hLast
  have hMask (j : Option (Fin 3)) : ζ ≤ v j ∧ v j ≤ ωℓ ∧ v j+η < ωA ∧ 0 < leakage j := by
    cases j with
    | none => exact ⟨hζℓ,le_rfl,hℓK.trans (hKg.trans hgA),by norm_num [leakage]⟩
    | some j =>
      obtain ⟨_,_,hΖ,hV,hK⟩ := hDays (vClock j) (hClockBand j)
      change ζ ≤ vClock j+η ∧ vClock j+η ≤ ωℓ ∧ vClock j+η+η < ωA ∧ 0 < (2:ℝ)
      change vClock j+3*η < ωℓ at hV
      have hη₀ : 0 < η := hη
      exact ⟨hΖ,by linarith only [hV,hη₀],hK.trans (hKg.trans hgA),by norm_num⟩
  have hFamily := eventually_shortRange_native_directedFamily (D₁ := D+1) v leakage hη.le hηζ hη hMask
    hAW ((show ω₁ < ωA by linarith only [hωA,hεa]).trans hA₁) hq hC hA hB
  filter_upwards [eventually_ge_atTop (5:ℕ),hFamily] with n hn hFamily
  intro Ω inst P instP m hm T k₀ K center N cut core ell left right outerLeft outerRight ℱ
    hT hWide hCenterL hCenterR hHalo l r hL hR X noise F Γ rates initial rank good hX hΓ hRates hGood hGoodP
    hRank hCont hSignal hSol hXP hFP hData particleDrift exterior reference ρ floor cap rigidWide rigidFlat
    L S ready hReady
  have hN₅ : 5 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 5).trans hN₅
  have hN₀ := zero_lt_one.trans_le hN₁
  have hσ : (Real.sqrt (2*N⁻¹))^2 = 2/N := by rw [Real.sq_sqrt (by positivity),div_eq_mul_inv]
  obtain ⟨G,hGM,hGSub,hGP,hMaskG⟩ := hFamily P m hm T k₀ K center hT hWide hCenterL hCenterR hHalo
    X noise F Γ rates initial rank (Real.sqrt (2*N⁻¹)) good hX hΓ hRates hGood
    (by simpa only [show D+1+1=D+2 by ring] using hGoodP) hσ hRank hCont hSignal hSol hXP hFP hData
  obtain ⟨E,hEM,hES,hEP,hE⟩ := exists_measurable_subset_with_ae_predicate P G hGM hReady
  refine ⟨E,hEM,hES.trans hGSub,hEP.trans (hGP.trans ?_),?_⟩
  · have hp : N^(-(D+1+1)) ≤ N^(-(D+1)) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    have hPow : N*N^(-(D+1)) = N^(-D) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN₀,show (1:ℝ)+(-(D+1)) = -D by ring]
    have hCard : (Fintype.card (Option (Fin 3)):ℝ≥0∞) = 4 := by norm_num [Fintype.card_option]
    rw [hCard]
    calc
      _ ≤ ENNReal.ofReal (N^(-(D+1)))+4*ENNReal.ofReal (N^(-(D+1))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hp) le_rfl
      _ = ENNReal.ofReal (5*N^(-(D+1))) := by
        rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ← ENNReal.ofReal_add (Real.rpow_nonneg hN₀.le _) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hN₅ (by positivity)).trans_eq hPow)
  · intro w hw
    have hG : w ∈ G := hES hw
    have hLarge : L w := by
      unfold L
      rw [hL,hR]
      exact hMaskG w hG none
    have hShort (j : Fin 3) : S w j := by
      have h := hMaskG w hG (some j)
      change ShortRangeDirectedTailOn 0 T ⌊N^(vClock j+η)⌋₊ center.val core ⌊N^(vClock j+η+η)⌋₊
        (N^(-(2:ℝ))) (shortRangeRatePathKernel
          (shortRangeParticleRatePath left right ⌊N^(vClock j+η)⌋₊ N⁻¹ (X w))) at h
      rw [show vClock j+η+η=vClock j+2*η by ring] at h
      unfold S
      rw [hL,hR]
      exact h
    exact hE w hw (hGSub hG) hLarge hShort

end LevyProbe
