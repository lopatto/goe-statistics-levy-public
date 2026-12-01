module

public import Gaussian.ShortRangeProjectedLabelAverage
public import Gaussian.ShortRangeProjectedFullEndpoint

/-! A single probability estimate for the centered homogeneous comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval Interval NNReal ENNReal

namespace LevyProbe

private theorem measure_compl_inter_le_of_ae_restrict {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {G A : Set Ω} (hG : MeasurableSet G) (hA : ∀ᵐ p ∂P.restrict G, p ∈ A) :
    P (G ∩ A)ᶜ ≤ P Gᶜ := by
  have hNull : (P.restrict G) Aᶜ = 0 := ae_iff.1 hA
  rw [Measure.restrict_apply' hG] at hNull
  have hSub : (G ∩ A)ᶜ ⊆ Gᶜ ∪ (Aᶜ ∩ G) := by
    intro p hp
    by_cases hpG : p ∈ G
    · exact Or.inr ⟨fun hpA => hp ⟨hpG,hpA⟩,hpG⟩
    · exact Or.inl hpG
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans_eq (by rw [hNull,add_zero]))

/-- Fixed-label homogeneous comparisons and the shortened path FTC imply
one comparison of the full centered paths on the observed ranks and times.
The analytic and label-FTC assertions are needed only on the original
regularity event, and the exceptional event for a fixed label may depend
on that label. -/
theorem measure_shortRangeProjectedCentered_error_le_of_restrict
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {T : ℝ} {K ι : Type*} [MetricSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    {G : Ω × I → DysonWindowPath n T} {D : Ω × ℝ → DysonWindowPath n T} (hD : Measurable D)
    (X₀ X₁ : Ω → DysonWindowPath n T)
    {target : Ω → C(K,ι → ℝ)} (hTarget : Measurable target)
    {S : Ω → Set I} {L : Ω → ℝ≥0} (good : Set Ω) (hG : MeasurableSet good)
    {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    {error slack M close₀ close₁ : ℝ} (hError : 0 ≤ error) (hSlack : 0 < slack) (hM : 0 < M)
    (hData : ∀ᵐ ω ∂P.restrict good,
      LipschitzWith (L ω) (fun a : I => G (ω,a)) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val) ∧
      (∀ t i, ∫ a in (0:ℝ)..1, D (ω,a) t i = G (ω,1) t i-G (ω,0) t i) ∧
      (L ω:ℝ)+‖target ω‖ ≤ M)
    (hClose : ∀ᵐ ω ∂P.restrict good, ‖X₀ ω-G (ω,0)‖ ≤ close₀ ∧ ‖X₁ ω-G (ω,1)‖ ≤ close₁)
    (sectionGood : I → Set Ω) (hProb : ∀ a : I, P (sectionGood a)ᶜ ≤ ε)
    (hBound : ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 → ∀ᵐ ω ∂P.restrict good,
      ω ∈ sectionGood a → ∀ t i, |D (ω,a.val) (τ t) (rank i)-target ω t i| ≤ error) :
    P {ω | close₁+close₀+(error+slack) < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖} ≤
      ε₀+(ε₀+(ε+ε₀)/ENNReal.ofReal (slack/M)) := by
  let shared : Set Ω := {ω |
    LipschitzWith (L ω) (fun a : I => G (ω,a)) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
    (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val) ∧
    (∀ t i, ∫ a in (0:ℝ)..1, D (ω,a) t i = G (ω,1) t i-G (ω,0) t i) ∧
    ((L ω:ℝ)+‖target ω‖ ≤ M) ∧ ‖X₀ ω-G (ω,0)‖ ≤ close₀ ∧ ‖X₁ ω-G (ω,1)‖ ≤ close₁}
  let common := good ∩ shared
  have hShared : ∀ᵐ ω ∂P.restrict good, ω ∈ shared := by
    filter_upwards [hData,hClose] with ω hd hc
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2,hc⟩
  have hCommon : P commonᶜ ≤ ε₀ := (measure_compl_inter_le_of_ae_restrict P hG hShared).trans hGood
  let usable (a : I) : Set Ω := {ω |
    a.val ∈ Ioo (0:ℝ) 1 → ω ∈ sectionGood a → ∀ t i,
      |D (ω,a.val) (τ t) (rank i)-target ω t i| ≤ error}
  let available (a : I) := sectionGood a ∩ (good ∩ usable a)
  have hUsable (a : I) : ∀ᵐ ω ∂P.restrict good, ω ∈ usable a := by
    by_cases ha : a.val ∈ Ioo (0:ℝ) 1
    · filter_upwards [hBound a ha] with ω hb
      exact fun _ => hb
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have hSection (a : I) : P (available a)ᶜ ≤ ε+ε₀ := by
    change P (sectionGood a ∩ (good ∩ usable a))ᶜ ≤ _
    rw [compl_inter]
    exact (measure_union_le _ _).trans (add_le_add (hProb a)
      ((measure_compl_inter_le_of_ae_restrict P hG (hUsable a)).trans hGood))
  have hShort := measure_shortRangeProjectedLabelEndpoint_error_le_of_sections P τ rank hD hTarget
    common hCommon hError hSlack hM
    (fun ω hω => ⟨hω.2.1,hω.2.2.1,hω.2.2.2.1,hω.2.2.2.2.1,hω.2.2.2.2.2.1⟩)
    available hSection (fun a ha ω hω => hω.2.2 ha hω.1)
  exact measure_shortRangeProjectedFullEndpoint_error_le P τ rank X₀ X₁
    (fun ω => G (ω,0)) (fun ω => G (ω,1)) target common hCommon
    (fun ω hω => hω.2.2.2.2.2.2) hShort

end LevyProbe
