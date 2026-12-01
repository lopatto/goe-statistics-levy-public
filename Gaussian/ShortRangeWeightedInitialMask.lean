module

public import Gaussian.ShortRangeLocalizationWeight

/-! A good initial event suffices for the weighted maximal estimate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Interval NNReal ENNReal

namespace LevyProbe

/-- The initial weighted energy need only be bounded on the initial good event.
Masking the entire amplitude by that event preserves its adapted finite-variation equation. -/
theorem measure_shortRange_weightedPaths_safeCrossing_le_of_initial_bound
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r : ℝ → ι → Ω → ℝ)
    (hx0 : ∀ i, Measurable[ℱ 0] (x 0 i))
    (hf0 : ∀ i, Measurable[ℱ 0] (f 0 i))
    (hdA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (d s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hdC : ∀ w i, Continuous (fun s => d s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ q C : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hq : 0 < q) (hC : 0 ≤ C)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hDF : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      f s i w = f 0 i w + ∫ u in (0:ℝ)..s, d u i w)
    (hDX : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      x s i w = x 0 i w + σ*(B i s.toNNReal w-B i 0 w) + ∫ u in (0:ℝ)..s, r u i w) :
    let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(f s i w)^2
    let drift (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*f s i w*d s i w +
      (f s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
    (∀ᵐ w ∂P, w ∈ G 0 → E 0 w ≤ C) →
    (∀ s ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, w ∈ G s → drift s w ≤ K*E s w) →
    P {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, q < E s w} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*C/q) := by
  classical
  intro E drift hI₀ hDrift
  let A := G 0
  let F (s : ℝ) (i : ι) := A.indicator (f s i)
  let D (s : ℝ) (i : ι) := A.indicator (d s i)
  let E' (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(F s i w)^2
  let drift' (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*F s i w*D s i w +
      (F s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
  have hA : MeasurableSet[ℱ 0] A := hG 0
  have hF₀ (i : ι) : Measurable[ℱ 0] (F 0 i) := by
    let _ : MeasurableSpace Ω := ℱ 0
    exact (hf0 i).indicator hA
  have hDA (s : ℝ≥0) (i : ι) : Measurable[ℱ s] (D s i) := by
    let _ : MeasurableSpace Ω := ℱ s
    exact (hdA s i).indicator (ℱ.mono zero_le _ hA)
  have hDC (w : Ω) (i : ι) : Continuous (fun s => D s i w) := by
    by_cases hw : w ∈ A
    · simpa only [D,indicator_of_mem hw] using hdC w i
    · simpa only [D,indicator_of_notMem hw] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  have hDF' : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      F s i w = F 0 i w + ∫ u in (0:ℝ)..s, D u i w := by
    filter_upwards [hDF] with w hw s hs i
    by_cases hAw : w ∈ A
    · simpa only [F,D,indicator_of_mem hAw] using hw s hs i
    · simp only [F,D,indicator_of_notMem hAw,intervalIntegral.integral_zero,add_zero]
  have hEA (s : ℝ) (w : Ω) (hw : w ∈ A) : E' s w = E s w := by simp only [E',F,indicator_of_mem hw,E]
  have hEAc (s : ℝ) (w : Ω) (hw : w ∉ A) : E' s w = 0 := by
    simp only [E',F,indicator_of_notMem hw,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero]
  have hD' (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ∀ᵐ w ∂P, w ∈ G s → drift' s w ≤ K*E' s w := by
    filter_upwards [hDrift s hs] with w hw hGs
    by_cases hAw : w ∈ A
    · rw [show drift' s w = drift s w by simp only [drift',drift,D,F,indicator_of_mem hAw],hEA s w hAw]
      exact hw hGs
    · rw [hEAc s w hAw]
      simp only [drift',D,F,indicator_of_notMem hAw,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
        add_zero,Finset.sum_const_zero,le_refl]
  have hInit (w : Ω) : 0 ≤ E' 0 w := Finset.sum_nonneg fun i _ => mul_nonneg (hg₀ _) (sq_nonneg _)
  have hI' : ∀ᵐ w ∂P, E' 0 w ≤ C := by
    filter_upwards [hI₀] with w hw
    by_cases hAw : w ∈ A
    · rw [hEA 0 w hAw]
      exact hw hAw
    · rw [hEAc 0 w hAw]
      exact hC
  have hEM : Measurable (E' 0) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (hg.continuous.measurable.comp ((hx0 i).mono (ℱ.le _) le_rfl)).mul
      (((hF₀ i).mono (ℱ.le _) le_rfl).pow_const _)
  have hInt : Integrable (E' 0) P := Integrable.of_bound hEM.aestronglyMeasurable C
    (hI'.mono fun w hw => by rw [Real.norm_eq_abs,abs_of_nonneg (hInit w)]; exact hw)
  have hE : (∫ w, E' 0 w ∂P) ≤ C := by
    have h := integral_mono_ae hInt (integrable_const C) hI'
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hB' := measure_shortRange_locallyBoundedWeightedPaths_safeCrossing_le hB
    (fun t i => (hB i).adapted t) hBC T G hG hOpen x F D r hx0 hF₀ hDA hrA hDC hrC
    hg hg₀ hM hK hq hgB hg₁ hg₂ hg₃ hDF' hDX hInt hD'
  refine (measure_mono ?_).trans (hB'.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)) hq.le)))
  intro w hw
  obtain ⟨hwG,s,hs,hBig⟩ := hw
  have hAw : w ∈ A := hwG 0 (left_mem_Icc.2 (NNReal.coe_nonneg T))
  refine ⟨hwG,s,hs,?_⟩
  change q < E' s w
  rwa [hEA s w hAw]

end LevyProbe
