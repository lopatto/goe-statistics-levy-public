module

public import Gaussian.DysonClusterFilteredExpectation
public import Gaussian.DysonClusterRadiusCrossing

/-! The radial logarithmic crossing estimate for an adapted capped cluster. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal ENNReal Topology

namespace LevyProbe

/-- Instantiate the critical radius barrier on the same past-adapted window as the
underlying rank Brownian increments. -/
theorem measure_dysonCluster_filteredRadiusPrefixCrossing_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} (hab : a ≤ b)
    (A : Set Ω) (hA : MeasurableSet[ℱ a] A)
    (G : ℝ → Set Ω) (hG : ∀ s, MeasurableSet (G s)) (hGA : ∀ s : ℝ≥0, a ≤ s → MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x r H : ℝ → Ω → ι → ℝ) (Δ : ℝ≥0 → ℝ≥0 → Ω → ι → ℝ)
    (hx : ∀ s, Measurable (x s)) (hxA : ∀ s : ℝ≥0, Measurable[ℱ s] (x s))
    (hxC : ∀ w, Continuous (fun s => x s w))
    (hrC : ∀ w i, Continuous (fun s => r s w i)) (hrA : ∀ s : ℝ≥0, Measurable[ℱ s] (r s))
    (C : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hSym : ∀ i j, C j i = C i j)
    {i j : ι} (hij : i ≠ j) (hPair : 1 ≤ C i j) {N M c ℓ d U K J : ℝ}
    (hN : 0 < N) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hℓ : 0 < ℓ) (hℓd : ℓ < d) (hdU : d ≤ U)
    (hInc : ∀ (u w : ℝ≥0) (h : u ≤ w), a ≤ u → w ≤ b →
      HasLaw (Δ u w) (Measure.pi fun _ : ι => gaussianReal 0
        ⟨(2/N)*((w:ℝ)-(u:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ u w) inferInstance) (ℱ u) P)
    (hPath : ∀ (u w : ℝ≥0), u ≤ w → a ≤ u → w ≤ b → ∀ᵐ p ∂P,
      x w p = x u p + Δ u w p + fun i => ∫ s in (u:ℝ)..w, r s p i)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |r s w i| ≤ J)
    (hxB : ∀ s ∈ Icc (a:ℝ) b, ∀ᵐ w ∂P, w ∈ G s → ‖x s w‖ ≤ K) :
    let v := 2/N
    let F := 2*(Real.sqrt (Fintype.card ι:ℝ)*M)
    let R (u : ℝ) (w : Ω) := dysonClusterRadiusSq (x u w)
    (4*F ≤ c*v) → (∀ δ ≤ U, F*Real.sqrt δ ≤ v/2) →
    (∀ᵐ w ∂P, w ∈ A → d ≤ R a w) →
    (∀ u ∈ Icc (a:ℝ) b, ∀ᵐ w ∂P, w ∈ A → w ∈ G u → ℓ ≤ R u w →
      R u w ≤ U ∧ (∀ a b, C a b ≠ 0 → x u w a ≠ x u w b) ∧
      (∀ a, |H u w a| ≤ M) ∧
      (∀ a, r u w a = N⁻¹*(∑ b, C a b/(x u w a-x u w b))+H u w a)) →
    P {w | w ∈ A ∧ ∃ u ∈ Icc (a:ℝ) b, R u w < ℓ ∧ ∀ s ∈ Icc (a:ℝ) u, w ∈ G s} ≤
      ENNReal.ofReal (max 0 (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c d)/
        (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c ℓ)) := by
  intro v F R hComp hSmall hInit hSafe
  have hAB : MeasurableSet A := ℱ.le a _ hA
  have hXC : ∀ᵐ w ∂P, ContinuousOn (fun s => x s w) (Icc (a:ℝ) b) := ae_of_all P fun w => (hxC w).continuousOn
  apply measure_dysonCluster_radiusPrefixCrossing_le (NNReal.coe_le_coe.mpr hab) A hAB G x r H
    (hx a).aemeasurable hXC C hC hSym hij hPair hN hM hc hℓ hℓd hdU hComp hSmall hInit hSafe
  intro f hf hBound hGen
  obtain ⟨D,hD,hF₀,hF₁,hF₂,hF₃⟩ := hBound
  let S (t : ℝ) : Set Ω := A ∩ G t ∩ {w | ℓ ≤ R t w}
  have hSM (t : ℝ) : MeasurableSet (S t) := (hAB.inter (hG t)).inter
    (measurableSet_le measurable_const (continuous_dysonClusterRadiusSq.measurable.comp (hx t)))
  have hSA (t : ℝ≥0) (ht : a ≤ t) : MeasurableSet[ℱ t] (S t) := by
    let _ : MeasurableSpace Ω := ℱ t
    exact ((ℱ.mono ht _ hA).inter (hGA t ht)).inter
      (measurableSet_le measurable_const (continuous_dysonClusterRadiusSq.measurable.comp (hxA t)))
  have hSO : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ S s} := by
    filter_upwards [hOpen] with w hw
    by_cases hAW : w ∈ A
    · have he : {s : ℝ | w ∉ S s} = {s : ℝ | w ∉ G s} ∪ {s : ℝ | R s w < ℓ} := by
        ext s
        by_cases hG : w ∈ G s <;> simp [S,hAW,hG,not_le]
      rw [he]
      exact hw.union (isOpen_lt (continuous_dysonClusterRadiusSq.comp (hxC w)) continuous_const)
    · have he : {s : ℝ | w ∉ S s} = univ := by ext s; simp [S,hAW]
      rw [he]
      exact isOpen_univ
  let v' : ℝ≥0 := ⟨2/N,by positivity⟩
  have hv' : 0 < v' := by
    change (0:ℝ) < 2/N
    positivity
  have hS (s : ℝ) (hs : s ∈ Icc (a:ℝ) b) : ∀ᵐ w ∂P, w ∈ S s →
      ‖x s w‖ ≤ K ∧ 0 ≤ dysonClusterTestGenerator f (v':ℝ) (x s w) (r s w) := by
    filter_upwards [hxB s hs,hGen s hs] with w hB hG hW
    exact ⟨hB hW.1.2,hG hW.1.1 hW.1.2 hW.2⟩
  have hExpect := integral_dysonCluster_filteredPaths_stopped_ge hab S hSM hSA hSO x r Δ
    hx hxA hXC hrC hrA hv' hInc hPath hf hD hK hJ hF₀ hF₁ hF₂ hF₃ hrB hS
  have he (w : Ω) : {s : ℝ | w ∉ S s} = {s | w ∉ A ∨ w ∉ G s ∨ R s w < ℓ} := by
    ext s
    by_cases hAW : w ∈ A <;> by_cases hG : w ∈ G s <;> simp [S,hAW,hG,not_le]
  simpa only [he] using hExpect

end LevyProbe
