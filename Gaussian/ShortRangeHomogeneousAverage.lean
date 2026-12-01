module

public import Gaussian.ShortRangeProjectedCenteredAverage
public import Gaussian.ShortRangeHomogeneousPathwise

/-! Full alpha averaging of the actual forced short-range derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix unitInterval Interval NNReal ENNReal

namespace LevyProbe

/-- The cutoff kernel need only satisfy the entry and tail estimates with
overwhelming probability for each fixed label, on its adapted realization.
The resulting estimate is simultaneous in the observed ranks and times. -/
theorem measure_shortRangeCenteredHomogeneous_error_le_of_sections
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {K ι : Type*}
    [MetricSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) (N : ℝ)
    (near core : Finset (Fin n)) (hSub : near ⊆ core) (Q : Matrix (Fin n) (Fin n) ℝ)
    {d : Ω → Fin n → ℝ} (hd : AEMeasurable d P)
    {G X : Ω × I → DysonWindowPath n T} {D : Ω × ℝ → DysonWindowPath n T} (hD : Measurable D)
    {ξ : Ω × I → ℝ → Fin n → ℝ} {S : Ω → Set I} {L : Ω → ℝ≥0}
    (X₀ X₁ : Ω → DysonWindowPath n T)
    (good : Set Ω) (hGoodSet : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    {small rough entry mid far bound slack M close₀ close₁ : ℝ}
    (hSmall : 0 ≤ small) (hRough : 0 ≤ rough) (hEntry : 0 ≤ entry) (hMid : 0 ≤ mid)
    (hFar : 0 ≤ far) (hBound : 0 ≤ bound) (hSlack : 0 < slack) (hM : 0 < M) :
    let target (ω : Ω) : C(K,ι → ℝ) := shortRangeHomogeneousTarget near Q rank (d ω)
    let error := T*(far*bound)+((near.card:ℝ)*entry*small+mid*small+far*rough)
    let R (f : DysonWindowPath n T) (t : ℝ) :=
      shortRangeMaskedComparisonRate J N (extendDysonWindowPath hT f t) (extendDysonWindowPath hT f t)
    (∀ᵐ ω ∂P.restrict good,
      LipschitzWith (L ω) (fun a : I => G (ω,a)) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      (∀ t i, ∫ a in (0:ℝ)..1, D (ω,a) t i = G (ω,1) t i-G (ω,0) t i) ∧
      ((L ω:ℝ)+‖target ω‖ ≤ M) ∧
      (∀ j ∈ core, |d ω j| ≤ small) ∧ (∀ j, |d ω j| ≤ rough) ∧
      ∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val ∧
        D (ω,a.val) ⟨0,left_mem_Icc.2 hT⟩ = d ω ∧ (∀ t, StrictMono (G (ω,a) t)) ∧
        ContinuousOn (ξ (ω,a)) (Ioc 0 T) ∧ IntervalIntegrable (ξ (ω,a)) volume 0 T ∧
        (∀ u ∈ Ioc 0 T, ∀ j ∈ core, ξ (ω,a) u j = 0) ∧
        (∀ u ∈ Ioc 0 T, ∀ j ∉ core, |ξ (ω,a) u j| ≤ bound) ∧
        ∀ q r : ℝ, 0 < q → r ≤ T → ShortRangeForcedSolutionOn (R (G (ω,a))) (ξ (ω,a))
          (extendDysonWindowPath hT (D (ω,a.val))) (Icc q r)) →
    (∀ a : I, ∀ᵐ ω ∂P.restrict good, a ∈ S ω ∧ G (ω,a) = X (ω,a)) →
    (∀ᵐ ω ∂P.restrict good, ‖X₀ ω-G (ω,0)‖ ≤ close₀ ∧ ‖X₁ ω-G (ω,1)‖ ≤ close₁) →
    ∀ (sectionGood : I → Set Ω), (∀ a : I, P (sectionGood a)ᶜ ≤ ε) →
    (∀ a : I, a.val ∈ Ioo (0:ℝ) 1 → ∀ ω ∈ sectionGood a,
      ∃ U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ, ShortRangeKernelOn (R (X (ω,a))) 0 T U ∧
        (∀ t i, ∀ j ∈ near, |U 0 (τ t).val (rank i) j-Q (rank i) j| ≤ entry) ∧
        (∀ t i, (∑ j ∈ core \ near, |U 0 (τ t).val (rank i) j|) ≤ mid) ∧
        ∀ t i, ∀ u ∈ Icc (0:ℝ) (τ t).val, (∑ j ∈ Finset.univ \ core, |U u (τ t).val (rank i) j|) ≤ far) →
    P {ω | close₁+close₀+(error+slack) < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖} ≤
      ε₀+(ε₀+(ε+ε₀)/ENNReal.ofReal (slack/M)) := by
  intro target error R hData hAgree hClose sectionGood hProb hKernel
  let d' := hd.mk d
  let target' (ω : Ω) : C(K,ι → ℝ) := shortRangeHomogeneousTarget near Q rank (d' ω)
  have hTarget' : Measurable target' :=
    (continuous_shortRangeHomogeneousTarget near Q rank).measurable.comp hd.measurable_mk
  have hD' : d =ᵐ[P] d' := hd.ae_eq_mk
  have hTarget : target =ᵐ[P] target' := hD'.mono fun ω h => congrArg (shortRangeHomogeneousTarget (K:=K) near Q rank) h
  have hTargetR := ae_mono (Measure.restrict_le_self (s:=good)) hTarget
  have hError : 0 ≤ error := by dsimp [error]; positivity
  have hGlobal : ∀ᵐ ω ∂P.restrict good,
      LipschitzWith (L ω) (fun a : I => G (ω,a)) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val) ∧
      (∀ t i, ∫ a in (0:ℝ)..1, D (ω,a) t i = G (ω,1) t i-G (ω,0) t i) ∧
      (L ω:ℝ)+‖target' ω‖ ≤ M := by
    filter_upwards [hData,hTargetR] with ω hω he
    obtain ⟨hLip,hFull,hFTC,hEnv,_,_,hSol⟩ := hω
    exact ⟨hLip,hFull,fun a ha hi => (hSol a ha hi).1,hFTC,he ▸ hEnv⟩
  have hPoint (a : I) (ha : a.val ∈ Ioo (0:ℝ) 1) : ∀ᵐ ω ∂P.restrict good,
      ω ∈ sectionGood a → ∀ t i, |D (ω,a.val) (τ t) (rank i)-target' ω t i| ≤ error := by
    filter_upwards [hData,hAgree a,hTargetR] with ω hω he htgt
    intro hωS
    obtain ⟨_,_,_,_,hSmallVec,hRoughVec,hSol⟩ := hω
    obtain ⟨_,hInit,hOrder,hCont,hInt,hZero,hF,hODE⟩ := hSol a he.1 ha
    obtain ⟨U,hU,hQE,hQM,hQT⟩ := hKernel a ha ω hωS
    rw [← he.2] at hU
    have hEst := ShortRangeKernelOn.abs_label_sub_homogeneousTarget hT τ rank J hJ N hOrder
      hCont hInt near core hSub Q hInit hSmall hRough hFar hBound hSmallVec hRoughVec hZero hF
      hU hODE hQE hQM hQT
    rw [← htgt]
    exact hEst
  have hResult := measure_shortRangeProjectedCentered_error_le_of_restrict P τ rank hD X₀ X₁
    hTarget' good hGoodSet hGood hError hSlack hM hGlobal hClose sectionGood hProb hPoint
  have hEvent : {ω | close₁+close₀+(error+slack) < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target ω‖} =ᵐ[P]
      {ω | close₁+close₀+(error+slack) < ‖shortRangeRankTimeProjection τ rank (X₁ ω-X₀ ω)-target' ω‖} := by
    filter_upwards [hTarget] with ω hω
    simp only [Set.mem_setOf_eq,hω]
  exact (measure_congr hEvent).trans_le hResult

end LevyProbe
