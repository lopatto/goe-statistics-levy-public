module

public import Gaussian.DysonClusterBarrierDrift
public import Gaussian.DysonClusterBarrierParameters
public import Gaussian.DysonClusterGridStep
public import Gaussian.DysonClusterPrefixCrossing

/-! The critical barrier controls small-radius crossings uniformly in the gap caps. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace LevyProbe

/-- A stopped radial expectation for bounded smooth tests yields a probability
bound whose numerator is independent of the lower radius threshold. -/
theorem measure_dysonCluster_radiusPrefixCrossing_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {s t : ℝ} (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet A) (G : ℝ → Set Ω)
    (x r H : ℝ → Ω → ι → ℝ)
    (hx : AEMeasurable (x s) P)
    (hxC : ∀ᵐ w ∂P, ContinuousOn (fun u => x u w) (Icc s t))
    (C : ι → ι → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hSym : ∀ i j, C j i = C i j)
    {i j : ι} (hij : i ≠ j) (hPair : 1 ≤ C i j)
    {N M c ℓ d U : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hℓ : 0 < ℓ) (hℓd : ℓ < d) (hdU : d ≤ U) :
    let v := 2/N
    let F := 2*(Real.sqrt (Fintype.card ι:ℝ)*M)
    let R (u : ℝ) (w : Ω) := dysonClusterRadiusSq (x u w)
    let τ (w : Ω) := sInf ((Icc s t ∩ {u | w ∉ A ∨ w ∉ G u ∨ R u w < ℓ}) ∪ {t})
    (4*F ≤ c*v) → (∀ δ ≤ U, F*Real.sqrt δ ≤ v/2) →
    (∀ᵐ w ∂P, w ∈ A → d ≤ R s w) →
    (∀ u ∈ Icc s t, ∀ᵐ w ∂P, w ∈ A → w ∈ G u → ℓ ≤ R u w →
      R u w ≤ U ∧ (∀ a b, C a b ≠ 0 → x u w a ≠ x u w b) ∧
      (∀ a, |H u w a| ≤ M) ∧
      (∀ a, r u w a = N⁻¹*(∑ b, C a b/(x u w a-x u w b))+H u w a)) →
    (∀ f : ℝ → ℝ, ContDiff ℝ 3 f →
      (∃ K ≥ 0, (∀ z, |f z| ≤ K) ∧ (∀ z, |deriv f z| ≤ K) ∧
        (∀ z, |deriv (deriv f) z| ≤ K) ∧ (∀ z, |iteratedDeriv 3 f z| ≤ K)) →
      (∀ u ∈ Icc s t, ∀ᵐ w ∂P, w ∈ A → w ∈ G u → ℓ ≤ R u w →
        0 ≤ dysonClusterTestGenerator f v (x u w) (r u w)) →
      Integrable (fun w => f (R (τ w) w)) P ∧
        (∫ w, f (R s w) ∂P) ≤ ∫ w, f (R (τ w) w) ∂P) →
    P {w | w ∈ A ∧ ∃ u ∈ Icc s t, R u w < ℓ ∧ ∀ a ∈ Icc s u, w ∈ G a} ≤
      ENNReal.ofReal (max 0 (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c d)/
        (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c ℓ)) := by
  intro v F R τ hComp hSmall hInit hSafe hExpect
  have hd : 0 < d := hℓ.trans hℓd
  have hU : 0 < U := hd.trans_le hdU
  have hℓU : ℓ ≤ U := hℓd.le.trans hdU
  obtain ⟨f,hf,hMono,hUpper,hLower,hExact,K,hK,hCap,h₁,h₂,h₃⟩ :=
    exists_dysonCluster_boundedBarrier hℓ hℓU hc
  have hGen (u : ℝ) (hu : u ∈ Icc s t) : ∀ᵐ w ∂P, w ∈ A → w ∈ G u → ℓ ≤ R u w →
      0 ≤ dysonClusterTestGenerator f v (x u w) (r u w) := by
    filter_upwards [hSafe u hu] with w hw hA hG hR
    obtain ⟨hRU,hGap,hForce,hDrift⟩ := hw hA hG hR
    obtain ⟨_,hF₁,hF₂⟩ := hExact _ ⟨hR,hRU⟩
    exact dysonCluster_barrierGenerator_nonneg (x u w) (r u w) (H u w) C hC hSym hij hPair
      hGap hN hM hc hForce hDrift (hℓ.trans_le hR) (hSmall _ hRU) hComp hF₁ hF₂
  obtain ⟨hInt,hMean⟩ := hExpect f hf ⟨K,hK,hCap,h₁,h₂,h₃⟩ hGen
  have hp : ℓ < 2*U := hℓd.trans_le (hdU.trans (by linarith only [hU]))
  have hq : dysonClusterLogSqrt c ℓ < dysonClusterLogSqrt c (2*U) :=
    add_lt_add_of_lt_of_le (Real.log_lt_log hℓ hp)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.le) hc)
  have hRc : ∀ᵐ w ∂P, ContinuousOn (fun u => R u w) (Icc s t) :=
    hxC.mono fun _ hw => continuous_dysonClusterRadiusSq.comp_continuousOn hw
  have hInitial : ∀ᵐ w ∂P, w ∈ A → dysonClusterLogSqrt c d ≤ f (R s w) := by
    filter_upwards [hInit] with w hw hA
    rw [← (hExact d ⟨hℓd.le,hdU⟩).1]
    exact hMono (hw hA)
  have hI₀ : Integrable (fun w => f (R s w)) P := Integrable.of_bound
    (hf.continuous.measurable.comp_aemeasurable
      (continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable hx)).aestronglyMeasurable K
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hCap _)
  exact measure_dysonCluster_lowerPrefixCrossing_le hst hq A hA G R f hRc hUpper hLower hInitial hI₀ hInt hMean

end LevyProbe
