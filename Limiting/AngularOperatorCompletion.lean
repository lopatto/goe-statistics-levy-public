module

public import Limiting.AngularOperatorContracts
public import Limiting.AngularWeightedCompletion
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

/-! Complete the smooth weighted angular operator while preserving its exact integral values. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The smooth estimate needed to pass the angular operator to the weighted completion. -/
def SmoothPositiveAngularLipschitzOn {r : ℝ} (hr : 0 < r) (Z : Set ℂ)
    (S : ℂ → AngularProfilePair → AngularProfilePair) : Prop :=
  ∀ M d K : ℝ, 0 < M → 0 < d → 0 < K → ∃ L : ℝ, 0 ≤ L ∧
    ∀ z ∈ Z, ‖z‖ ≤ M → ∀ F G : AngularProfilePair,
      F ∈ angularC1Pairs hr → G ∈ angularC1Pairs hr →
      ‖F‖ ≤ K → ‖G‖ ≤ K → (∀ a : AngularSegment, d ≤ (F.1 a).re) →
      (∀ a : AngularSegment, d ≤ (G.1 a).re) → ‖S z F-S z G‖ ≤ L*‖F-G‖

/-- The open-half-plane smooth estimate used in the local law. -/
abbrev SmoothPositiveAngularLipschitz {r : ℝ} (hr : 0 < r)
    (S : ℂ → AngularProfilePair → AngularProfilePair) : Prop :=
  SmoothPositiveAngularLipschitzOn hr {z : ℂ | 0 < z.im} S

/-- The exact weighted graph domain on which all normalized directions have positive real part. -/
def positiveAngularGraph {r : ℝ} (hr : r < 1) : Set AngularProfilePair :=
  {F | F ∈ angularWeightedGraphSpace hr ∧ ∀ a : AngularSegment, 0 < (F.1 a).re}

/-- A strictly positive profile on the compact segment has a common positive lower bound. -/
theorem exists_segment_realFloor (F : AngularProfilePair)
    (hF : ∀ a : AngularSegment, 0 < (F.1 a).re) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : AngularSegment, d ≤ (F.1 a).re := by
  let u : AngularSegment := ⟨0,le_rfl,zero_le_one⟩
  have hC : Continuous (fun a : AngularSegment => (F.1 a).re) := Complex.continuous_re.comp F.1.continuous
  obtain ⟨a,_,ha⟩ := (isCompact_univ : IsCompact (univ : Set AngularSegment)).exists_isMinOn
    ⟨u,mem_univ u⟩ hC.continuousOn
  exact ⟨(F.1 a).re,hF a,fun b => ha (mem_univ b)⟩

/-- Smooth angular profiles approximate each member of the weighted graph. -/
theorem exists_smoothAngularSeq {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁) :
    ∃ u : ℕ → AngularProfilePair, (∀ n, u n ∈ angularC1Pairs hr) ∧ Tendsto u atTop (𝓝 F) := by
  apply mem_closure_iff_seq_limit.mp
  rw [closure_angularC1Pairs_eq_graph hr hr₁]
  exact hF

/-- One fixed smooth approximation of each weighted graph element. -/
def smoothAngularSeq {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁) : ℕ → AngularProfilePair :=
  (exists_smoothAngularSeq hr hr₁ hF).choose

theorem smoothAngularSeq_mem {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁) (n : ℕ) :
    smoothAngularSeq hr hr₁ hF n ∈ angularC1Pairs hr :=
  (exists_smoothAngularSeq hr hr₁ hF).choose_spec.1 n

theorem smoothAngularSeq_tendsto {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁) :
    Tendsto (smoothAngularSeq hr hr₁ hF) atTop (𝓝 F) :=
  (exists_smoothAngularSeq hr hr₁ hF).choose_spec.2

theorem eventually_smoothAngularSeq_bounds {r d K : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁)
    (hd : 0 < d) (hK : ‖F‖ ≤ K) (hPos : ∀ a : AngularSegment, d ≤ (F.1 a).re) :
    ∀ᶠ n : ℕ in atTop,
      ‖smoothAngularSeq hr hr₁ hF n‖ ≤ K+1 ∧ ∀ a : AngularSegment, d/2 ≤ ((smoothAngularSeq hr hr₁ hF n).1 a).re := by
  let u := smoothAngularSeq hr hr₁ hF
  have hu := smoothAngularSeq_tendsto hr hr₁ hF
  have hD := Metric.tendsto_nhds.1 hu (min (d/2) 1) (lt_min (half_pos hd) zero_lt_one)
  filter_upwards [hD] with n hn
  have hNear : ‖u n-F‖ < min (d/2) 1 := by simpa only [dist_eq_norm] using hn
  have hN : ‖u n‖ ≤ K+1 := by
    have h := norm_add_le (u n-F) F
    rw [sub_add_cancel] at h
    linarith [hNear.trans_le (min_le_right _ _)]
  refine ⟨hN,fun a => ?_⟩
  have hR : (F.1 a).re-((u n).1 a).re ≤ ‖F-u n‖ := by
    have hVal : ‖(F-u n).1 a‖ ≤ ‖F-u n‖ :=
      ((F-u n).1.norm_coe_le_norm a).trans (le_max_left _ _)
    exact (Complex.re_le_norm ((F-u n).1 a)).trans hVal
  rw [norm_sub_rev] at hR
  linarith [hPos a,hNear.trans_le (min_le_left _ _)]

/-- The completed operator is the limit along a sequence of smooth profiles. -/
def completeSmoothAngularOperator {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (S : ℂ → AngularProfilePair → AngularProfilePair) (z : ℂ) (F : AngularProfilePair) : AngularProfilePair := by
  classical
  exact if hF : F ∈ angularWeightedGraphSpace hr₁ then
      limUnder atTop (fun n => S z (smoothAngularSeq hr hr₁ hF n))
    else 0

theorem tendsto_completeSmoothAngularOperator {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {D : Set ℂ} {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitzOn hr D S)
    {z : ℂ} (hz : z ∈ D) {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁)
    (hPos : ∀ a : AngularSegment, 0 < (F.1 a).re) :
    Tendsto (fun n => S z (smoothAngularSeq hr hr₁ hF n)) atTop
      (𝓝 (completeSmoothAngularOperator hr hr₁ S z F)) := by
  let u := smoothAngularSeq hr hr₁ hF
  have hu := smoothAngularSeq_tendsto hr hr₁ hF
  obtain ⟨d,hd,hP⟩ := exists_segment_realFloor F hPos
  let K := ‖F‖+1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let M := max 1 ‖z‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨L,hL₀,hLip⟩ := hL M (d/2) K hM (half_pos hd) hK
  have hBounds := eventually_smoothAngularSeq_bounds hr hr₁ hF hd (le_refl ‖F‖) hP
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hBounds
  have hC : CauchySeq (fun n => S z (u n)) := by
    apply Metric.cauchySeq_iff.2
    intro e he
    have hL₁ : 0 < L+1 := add_pos_of_nonneg_of_pos hL₀ zero_lt_one
    obtain ⟨N₁,hN₁⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq (e/(L+1)) (div_pos he hL₁)
    refine ⟨max N₀ N₁,fun m hm n hn => ?_⟩
    obtain ⟨hmB,hmP⟩ := hN₀ m ((le_max_left _ _).trans hm)
    obtain ⟨hnB,hnP⟩ := hN₀ n ((le_max_left _ _).trans hn)
    have hmn := hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    rw [dist_eq_norm] at hmn ⊢
    calc
      _ ≤ L*‖u m-u n‖ := hLip z hz (le_max_right _ _) _ _
        (smoothAngularSeq_mem hr hr₁ hF m) (smoothAngularSeq_mem hr hr₁ hF n) hmB hnB hmP hnP
      _ ≤ (L+1)*‖u m-u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < e := by
        have heq : (L+1)*(e/(L+1)) = e := by field_simp [hL₁.ne']
        rw [← heq]
        exact mul_lt_mul_of_pos_left hmn hL₁
  simpa only [completeSmoothAngularOperator,dite_eq_left hF] using hC.tendsto_limUnder

/-- A Lipschitz bound on smooth positive profiles passes to the weighted graph. -/
theorem uniformPositiveAngularLipschitzOn_completeSmoothAngularOperator {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {Z : Set ℂ} {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitzOn hr Z S) (ε : ℝ) :
    UniformPositiveAngularLipschitzOn hr₁ Z ε (completeSmoothAngularOperator hr hr₁ S) := by
  intro d K hd hK
  let M := max 1 ε⁻¹
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨L,hL₀,hLip⟩ := hL M (d/2) (K+1) hM (half_pos hd) (add_pos hK zero_lt_one)
  refine ⟨L,hL₀,?_⟩
  intro z hz hZ F G hF hG hFK hGK hFP hGP
  let u := smoothAngularSeq hr hr₁ hF
  let v := smoothAngularSeq hr hr₁ hG
  let U := completeSmoothAngularOperator hr hr₁ S
  have hU := tendsto_completeSmoothAngularOperator hr hr₁ hL hz hF (fun a => hd.trans_le (hFP a))
  have hV := tendsto_completeSmoothAngularOperator hr hr₁ hL hz hG (fun a => hd.trans_le (hGP a))
  have hu := smoothAngularSeq_tendsto hr hr₁ hF
  have hv := smoothAngularSeq_tendsto hr hr₁ hG
  have hLhs : Tendsto (fun n => ‖S z (u n)-S z (v n)‖) atTop (𝓝 ‖U z F-U z G‖) := (hU.sub hV).norm
  have hRhs : Tendsto (fun n => L*‖u n-v n‖) atTop (𝓝 (L*‖F-G‖)) := ((hu.sub hv).norm.const_mul L)
  apply le_of_tendsto_of_tendsto hLhs hRhs
  filter_upwards [eventually_smoothAngularSeq_bounds hr hr₁ hF hd hFK hFP,
    eventually_smoothAngularSeq_bounds hr hr₁ hG hd hGK hGP] with n hnF hnG
  exact hLip z hz (hZ.trans (le_max_right _ _)) _ _ (smoothAngularSeq_mem hr hr₁ hF n)
    (smoothAngularSeq_mem hr hr₁ hG n) hnF.1 hnG.1 hnF.2 hnG.2

/-- Completing the smooth operator preserves its weighted graph and exact
integral values whenever the scalar integral is continuous on the positive domain. -/
theorem isWeightedAngularUpsilonOn_completeSmoothAngularOperator {β r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {Z : Set ℂ} {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitzOn hr Z S)
    (hS : ∀ z ∈ Z, ∀ F : AngularProfilePair,
      F ∈ angularC1Pairs hr → (∀ a : AngularSegment, 0 < (F.1 a).re) →
      S z F ∈ angularWeightedGraphSpace hr₁ ∧ ∀ a : AngularSegment,
      angularProfileValueEval a (S z F) = angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a))
    (hValue : ∀ z ∈ Z, ∀ a : AngularSegment,
      ContinuousOn (fun F => angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)) (positiveAngularGraph hr₁)) :
    IsWeightedAngularUpsilonOn β hr₁ Z (completeSmoothAngularOperator hr hr₁ S) := by
  intro z hz F hF hP
  let u := smoothAngularSeq hr hr₁ hF
  let T := completeSmoothAngularOperator hr hr₁ S z F
  obtain ⟨d,hd,hD⟩ := exists_segment_realFloor F hP
  have hB := eventually_smoothAngularSeq_bounds hr hr₁ hF hd (le_refl ‖F‖) hD
  have hPos : ∀ᶠ n in atTop, ∀ a : AngularSegment, 0 < ((u n).1 a).re :=
    hB.mono fun n hn a => (half_pos hd).trans_le (hn.2 a)
  have hUG : ∀ n, u n ∈ angularWeightedGraphSpace hr₁ := by
    intro n
    have hm := subset_closure (smoothAngularSeq_mem hr hr₁ hF n)
    rw [closure_angularC1Pairs_eq_graph hr hr₁] at hm
    exact hm
  have hDom : ∀ᶠ n in atTop, u n ∈ positiveAngularGraph hr₁ := hPos.mono fun n hn => ⟨hUG n,hn⟩
  have hLimit := tendsto_completeSmoothAngularOperator hr hr₁ hL hz hF hP
  have hImg : ∀ᶠ n in atTop, S z (u n) ∈ angularWeightedGraphSpace hr₁ :=
    hPos.mono fun n hn => (hS z hz (u n) (smoothAngularSeq_mem hr hr₁ hF n) hn).1
  refine ⟨(isClosed_angularWeightedGraphSpace hr₁).mem_of_tendsto hLimit hImg,fun a => ?_⟩
  let Q (F : AngularProfilePair) := angularUpsilonTransform β z
    (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)
  have hWithin : Tendsto u atTop (𝓝[positiveAngularGraph hr₁] F) :=
    tendsto_nhdsWithin_iff.2 ⟨smoothAngularSeq_tendsto hr hr₁ hF,hDom⟩
  have hQ : Tendsto (fun n => Q (u n)) atTop (𝓝 (Q F)) :=
    ((hValue z hz a) F ⟨hF,hP⟩).tendsto.comp hWithin
  have hEval := (angularProfileValueEval a).continuous.continuousAt.tendsto.comp hLimit
  have hEq : (fun n => angularProfileValueEval a (S z (u n))) =ᶠ[atTop] (fun n => Q (u n)) :=
    hPos.mono fun n hn => (hS z hz (u n) (smoothAngularSeq_mem hr hr₁ hF n) hn).2 a
  exact tendsto_nhds_unique hEval (hQ.congr' hEq.symm)

/-- Completing the smooth operator preserves its weighted graph and exact
integral values whenever the scalar integral is continuous on the positive domain. -/
theorem completeSmoothAngularOperator_represents {β r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {D : Set ℂ} {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitzOn hr D S)
    (hS : ∀ z ∈ D, ∀ F : AngularProfilePair,
      F ∈ angularC1Pairs hr → (∀ a : AngularSegment, 0 < (F.1 a).re) →
      S z F ∈ angularWeightedGraphSpace hr₁ ∧ ∀ a : AngularSegment,
      angularProfileValueEval a (S z F) = angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a))
    (hValue : ∀ z ∈ D, ∀ a : AngularSegment,
      ContinuousOn (fun F => angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)) (positiveAngularGraph hr₁)) :
    ∀ z ∈ D, ∀ F ∈ angularWeightedGraphSpace hr₁, (∀ a : AngularSegment, 0 < (F.1 a).re) →
      completeSmoothAngularOperator hr hr₁ S z F ∈ angularWeightedGraphSpace hr₁ ∧
      ∀ a : AngularSegment, angularProfileValueEval a (completeSmoothAngularOperator hr hr₁ S z F) =
        angularUpsilonTransform β z (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a) :=
  isWeightedAngularUpsilonOn_completeSmoothAngularOperator
    (Z := D) hr hr₁ hL hS hValue

theorem uniformPositiveAngularLipschitz_completeSmoothAngularOperator {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitz hr S) (ε : ℝ) :
    UniformPositiveAngularLipschitz hr₁ ε (completeSmoothAngularOperator hr hr₁ S) :=
  uniformPositiveAngularLipschitzOn_completeSmoothAngularOperator
    (Z := {z : ℂ | 0 < z.im}) hr hr₁ hL ε

theorem isWeightedAngularUpsilon_completeSmoothAngularOperator {β r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {S : ℂ → AngularProfilePair → AngularProfilePair}
    (hL : SmoothPositiveAngularLipschitz hr S)
    (hS : ∀ z : ℂ, 0 < z.im → ∀ F : AngularProfilePair,
      F ∈ angularC1Pairs hr → (∀ a : AngularSegment, 0 < (F.1 a).re) →
      S z F ∈ angularWeightedGraphSpace hr₁ ∧ ∀ a : AngularSegment,
      angularProfileValueEval a (S z F) = angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a))
    (hValue : ∀ z : ℂ, 0 < z.im → ∀ a : AngularSegment,
      ContinuousOn (fun F => angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)) (positiveAngularGraph hr₁)) :
    IsWeightedAngularUpsilon β hr₁ (completeSmoothAngularOperator hr hr₁ S) :=
  isWeightedAngularUpsilonOn_completeSmoothAngularOperator
    (Z := {z : ℂ | 0 < z.im}) hr hr₁ hL hS hValue

end LevyProbe
