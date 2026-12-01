module

public import Gaussian.ShortRangeActualFiniteSpeed
public import Gaussian.ShortRangeClassicalMeasuredInputs
public import Gaussian.ShortRangeNativeDirectedGuards
public import Gaussian.ShortRangeNativeWindowNumeric
public import Gaussian.ShortRangeDirectedTailWindows
public import Gaussian.ShortRangeDirectedCutoff

/-! The measured native forcing gives the actual directed finite-speed event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Matrix

namespace LevyProbe

/-- The exact centered-rank core and the selected shortened signal satisfy the
original two-time cutoff estimate, at every admissible native mask exponent.
The logarithmic bound is taken on the actual measured classical frame. -/
theorem eventually_shortRange_native_directedEvent
    {δ ζ v ε k g ωA ωW q ω₁ ωℓ C A B D₁ D₂ : ℝ}
    (hδ : 0 ≤ δ) (hδζ : δ < ζ) (hζv : ζ ≤ v) (hε : 0 < ε)
    (hvk : v+ε < k) (hkg : k < g) (hgA : g ≤ ωA) (hAW : ωA < ωW)
    (hω₁ : ω₁ < 1) (hvℓ : v ≤ ωℓ) (hq : 0 < q)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₂ : 0 < D₂) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
      (T : ℝ≥0) (k₀ K : ℕ) (origin : Fin n),
      let N := (n:ℝ)
      let cut := ⌊q*(k₀:ℝ)⌋₊
      let core := ⌊N^ωA⌋₊
      let drift := ⌊N^ωℓ⌋₊
      let left := origin.val-cut
      let right := origin.val+cut
      let outerLeft := origin.val-K
      let outerRight := origin.val+K
      let R := ⌊N^v⌋₊
      let speed := ⌊N^(v+ε)⌋₊
      let E := N^δ/N
      let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration Q m hm
      (T:ℝ) ≤ 10*N^ω₁/N → N^ωW ≤ (k₀:ℝ) → K ≤ origin.val → origin.val+K < n → cut+drift ≤ K →
      ∀ (X noise F Γ : Ω → DysonWindowPath n T) (rates : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ))
        (initial : Ω → Fin n → ℝ) (β : Fin n → ℝ≥0 → Ω → ℝ) (σ : ℝ) (good : Set Ω),
      Measurable X → Measurable[ℱ 0] Γ → Measurable[ℱ 0] rates →
      Q goodᶜ ≤ ENNReal.ofReal (N^(-(D₁+1))) → σ^2 = 2/N →
      (∀ i, IsFilteredPreBrownianReal ℱ (β i) Q) →
      (∀ᵐ w ∂Q, ∀ i, Continuous (fun t : ℝ≥0 => β i t w)) →
      (∀ᵐ w ∂Q, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, noise w t i = σ*β i t.val.toNNReal w) →
      (∀ᵐ w ∂Q, AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
        (shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right drift) N)
        (initial w) (noise w+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F w)) (X w) ∧
        ∀ t, StrictMono (X w t)) →
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w))) →
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F w))) →
      (∀ᵐ w ∂Q, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ), Monotone (Γ w t) ∧
        (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
          |X w t i-(Γ w t i-Γ w t origin)| ≤ E ∧
          |F w t i| ≤ A*Real.log N ∧ |rates w i t| ≤ B*Real.log N) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          |Γ w t i-Γ w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
          (Nat.dist i.val j.val:ℝ) ≤ N*C*|Γ w t i-Γ w t j|) ∧
        ∀ i j : Fin n, HasDerivWithinAt
          (fun s => Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) j-
            Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) i)
          (rates w i t-rates w j t) (Icc (0:ℝ) (T:ℝ)) t.val) →
      ∃ G : Set Ω, MeasurableSet G ∧ Q Gᶜ ≤ ENNReal.ofReal (N^(-D₁)) ∧
        ∀ w ∈ G, ShortRangeDirectedTailOn 0 T R origin.val core speed (N^(-D₂))
          (shortRangeRatePathKernel (shortRangeParticleRatePath left right R N⁻¹ (X w))) := by
  obtain ⟨Cψ,hCψ,hCutoff⟩ := exists_shortRange_directedCutoff
  let Hcoef := A+2*B
  have hHcoef : 0 ≤ Hcoef := by dsimp only [Hcoef]; positivity
  have hSc := eventually_shortRange_finiteSpeed_original_budgets hδ hδζ hζv hε hvk hkg hC
    hHcoef Cψ D₁ D₂
  filter_upwards [hSc,eventually_shortRange_native_directedGuards hAW hq,
    eventually_shortRange_native_timeGuard hω₁] with n hSc hRanks hClock
  intro Ω _ Q _ m hm T k₀ K origin N cut core drift left right outerLeft outerRight R speed E ℱ
    hT hW hK hSize hCut X noise F Γ rates initial β σ good hX hΓ hRates hGood hσ hBv hBc
    hNoise hSol hXP hFP hData
  obtain ⟨hn,hR,hrR,hDistance,hWgt,hH,hSmall,hError,hRank,hGuard,hWidth,hStep,hInit,hFar,_,hTail⟩ := hSc
  have hN : 0 < N := Nat.cast_pos.mpr (zero_lt_two.trans_le hn)
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ n
    exact_mod_cast (one_le_two.trans hn)
  let guard := ⌊N^g⌋₊
  let r := ⌊N^ζ⌋₊
  let H := Hcoef*(1+Real.log N)
  let c := 1/(8*(C+1))
  let M := N^(ε/2)
  let J := 2*(4*C+Hcoef)
  let halfWidth := N^k/N
  let bridge := core+speed
  let middle := bridge+speed
  let outer := middle+2*speed
  have hSpeedCore : speed ≤ core :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ (hvk.le.trans (hkg.le.trans hgA)))
  have hGuardCore : guard ≤ core := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ hgA)
  have hRdrift : R ≤ drift := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ hvℓ)
  have hT' : (T:ℝ) ≤ (R:ℝ) :=
    (hClock T hT).trans (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hR))
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨hCB,hBM,hMO,hLM,hRM,hRMN,hBuf⟩ :=
    hRanks k₀ K drift speed speed guard origin hW hK hSize hCut hSpeedCore le_rfl hGuardCore
  have ho : origin.val ∈ Icc outerLeft outerRight := by
    dsimp only [outerLeft,outerRight]
    exact ⟨Nat.sub_le ..,Nat.le_add_right ..⟩
  have hInputs (a : Fin n) (ha : a.val ∈ Icc outerLeft outerRight) := by
    have hM : Real.log N ≤ 1+Real.log N := by linarith
    have hDirect : ∀ᵐ w ∂Q, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
        HasDerivWithinAt (fun s => Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) a-
          Γ w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) s) origin)
          (rates w origin t-rates w a t) (Icc (0:ℝ) (T:ℝ)) t.val ∧
        |rates w origin t| ≤ B*(1+Real.log N) ∧ |rates w a t| ≤ B*(1+Real.log N) := by
      filter_upwards [hData] with w hw hGood t
      obtain ⟨_,hBounds,_,hDeriv⟩ := hw hGood t
      exact ⟨hDeriv origin a,((hBounds origin ho).2.2).trans (mul_le_mul_of_nonneg_left hM hB),
        ((hBounds a ha).2.2).trans (mul_le_mul_of_nonneg_left hM hB)⟩
    exact exists_shortRange_cutoffInputs_of_measuredClassicalRates Γ hΓ rates hRates X F origin a
      good N C E A B (1+Real.log N) hDirect (by
        filter_upwards [hData,hSol] with w hw hx hGood t
        obtain ⟨hMono,hBounds,hSpace,_⟩ := hw hGood t
        exact ⟨(hx.2 t).monotone,hMono,fun i hi => (hBounds i hi).1,
          fun i j hi hj => (hSpace i j hi hj).1,fun i j hi hj => (hSpace i j hi hj).2,
          fun i hi => ((hBounds i hi).2.1).trans (mul_le_mul_of_nonneg_left hM hA)⟩)

  obtain ⟨G,hGM,hGT,hKernel⟩ := exists_shortRange_actual_finiteSpeed_event Q m hm
    hn hrR hRdrift hR hT' X noise F hX initial β (σ:=σ)
    hNoise hBc (hSol.mono fun _ h => ⟨h.1,fun t => (h.2 t).injective⟩)
    good hD₂ hGood hWgt hC hH hc hσ hCψ hCutoff (ENNReal.ofReal_le_ofReal hTail)
    hWidth hGuard hRank hSmall hError hStep hInit hFar origin.val core bridge middle outer speed
    hCB hBM hMO hSpeedCore hLM hRM hRMN hDistance le_rfl hBuf hBv hXP hFP
    (by
      intro a ha
      obtain ⟨center,hRef,hM,hθ,hStep,hCP,hRP,hθM,hAt⟩ := hInputs a ha
      exact ⟨center,_,hRef,hM,hθ,hStep,hCP,hRP,hθM,hAt⟩)
  refine ⟨G,hGM,hGT,?_⟩
  intro w hw
  apply shortRange_directedTailOn_of_measurable_entries (zero_lt_two.trans_le hn)
    (X w) left right R origin.val core speed (inv_nonneg.mpr hN.le)
  intro s t hst
  exact hKernel w hw s ⟨hst.1,hst.2.1.trans hst.2.2⟩ t ⟨hst.2.1,hst.2.2⟩

end LevyProbe
