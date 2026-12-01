module

public import Gaussian.ShortRangeNativeDirectedEvent
public import Gaussian.ShortRangeDirectedFiniteMaskEvent

/-! The larger mask and the three clock masks use one actual sample event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Matrix

namespace LevyProbe

/-- Form the common Borel event for the prescribed finite family of
native directed cutoffs, keeping the same paths, rates and filtration for
each cutoff. The probability loss is the original good set and one tail
for each member of the family. -/
theorem eventually_shortRange_native_directedFamily
    {κ : Type*} [Fintype κ] {δ ζ ε ωA ωW q ω₁ ωℓ C A B D₁ : ℝ}
    (v D₂ : κ → ℝ)
    (hδ : 0 ≤ δ) (hδζ : δ < ζ) (hε : 0 < ε)
    (hMask : ∀ j, ζ ≤ v j ∧ v j ≤ ωℓ ∧ v j+ε < ωA ∧ 0 < D₂ j)
    (hAW : ωA < ωW) (hω₁ : ω₁ < 1) (hq : 0 < q)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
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
      let E := N^δ/N
      let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration Q m hm
      (T:ℝ) ≤ 10*N^ω₁/N → N^ωW ≤ (k₀:ℝ) → K ≤ origin.val → origin.val+K < n → cut+drift ≤ K →
      ∀ (X noise F Γ : Ω → DysonWindowPath n T) (rates : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ))
        (initial : Ω → Fin n → ℝ) (β : Fin n → ℝ≥0 → Ω → ℝ) (σ : ℝ) (good : Set Ω),
      Measurable X → Measurable[ℱ 0] Γ → Measurable[ℱ 0] rates →
      MeasurableSet good → Q goodᶜ ≤ ENNReal.ofReal (N^(-(D₁+1))) → σ^2 = 2/N →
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
      ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧
        Q Gᶜ ≤ ENNReal.ofReal (N^(-(D₁+1))) + (Fintype.card κ:ℝ≥0∞)*ENNReal.ofReal (N^(-D₁)) ∧
        ∀ w ∈ G, ∀ j : κ,
          let R := ⌊N^(v j)⌋₊
          let speed := ⌊N^(v j+ε)⌋₊
          ShortRangeDirectedTailOn 0 T R origin.val core speed (N^(-D₂ j))
            (shortRangeRatePathKernel (shortRangeParticleRatePath left right R N⁻¹ (X w))) := by
  let middle (j : κ) := (v j+ε+ωA)/2
  have hBetween (j : κ) : v j+ε < middle j ∧ middle j < ωA := by
    dsimp only [middle]
    exact ⟨by linarith only [(hMask j).2.2.1],by linarith only [(hMask j).2.2.1]⟩
  have hFamily := eventually_all.mpr fun j : κ =>
    eventually_shortRange_native_directedEvent (D₁:=D₁) hδ hδζ (hMask j).1 hε
      (hBetween j).1 (hBetween j).2 le_rfl hAW hω₁ (hMask j).2.1 hq
      hC hA hB (hMask j).2.2.2
  filter_upwards [hFamily] with n hFamily
  intro Ω _ Q _ m hm T k₀ K origin N cut core drift left right outerLeft outerRight E ℱ
    hT hW hK hSize hCut X noise F Γ rates initial β σ good hX hΓ hRates hGoodM hGood hσ hBv hBc
    hNoise hSol hXP hFP hData
  let ready (j : κ) (w : Ω) :=
    ShortRangeDirectedTailOn 0 T ⌊N^(v j)⌋₊ origin.val core ⌊N^(v j+ε)⌋₊ (N^(-D₂ j))
      (shortRangeRatePathKernel (shortRangeParticleRatePath left right ⌊N^(v j)⌋₊ N⁻¹ (X w)))
  refine exists_shortRange_common_finiteSpeed_event Q good hGoodM hGood ready ?_
  intro j
  exact hFamily j Q m hm T k₀ K origin hT hW hK hSize hCut X noise F Γ rates initial β σ good
    hX hΓ hRates hGood hσ hBv hBc hNoise hSol hXP hFP hData

end LevyProbe
