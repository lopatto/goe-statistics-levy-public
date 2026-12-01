module

public import Gaussian.ShortRangeWeightedMaximum
public import Gaussian.ShortRangePositionEnergyDrift
public import Gaussian.ShortRangeQuadraticCutoff

/-! Position-tail bounds before a safe exit of a capped Dyson process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- The chance of escaping a position bound before a gap exit is controlled
uniformly in the auxiliary gap cap. The proof uses the total position energy
and the cancellation of the singular reciprocal terms. -/
theorem measure_shortRange_positions_prefixCrossing_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x r force : ℝ → ι → Ω → ℝ)
    (hxA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (x s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hxC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => x s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {σ D M N R L : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hR : 0 < R) (hL : 0 < L)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |r s i w| ≤ D)
    (hX : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      x b i w-x a i w = σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, r s i w)
    (c : ι → ι → ℝ) (hSym : ∀ i j, c j i = c i j) (hMask : ∀ i j, c i j ≤ 1)
    (hSafe : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, w ∈ G s →
      (∀ i, |x s i w| ≤ L) ∧
      (∀ i j, c i j ≠ 0 → x s i w ≠ x s j w) ∧
      (∀ i, |force s i w| ≤ M) ∧
      (∀ i, r s i w = N⁻¹*(∑ j, c i j/(x s i w-x s j w))+force s i w))
    (hInitial : Integrable (fun w => ∑ i, (1+(x 0 i w)^2)) P) :
    let K := 1+M^2+σ^2+(Fintype.card ι:ℝ)/N
    P {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(∫ w, ∑ i, (1+(x 0 i w)^2) ∂P)/(1+R^2)) := by
  classical
  intro K
  obtain ⟨g,hg,hgPos,hgExact,D₀,hD₁,hDD,hgB,hg₁,hg₂,hg₃⟩ := exists_shortRange_quadraticCutoff hL D
  have hK : 0 ≤ K := by unfold K; positivity
  have hq : 0 < 1+R^2 := by positivity
  let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)
  have hInitM : Measurable (E 0) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact hg.continuous.measurable.comp ((hxA 0 i).mono (ℱ.le _) le_rfl)
  have hInitLe (w : Ω) : E 0 w ≤ ∑ i, (1+(x 0 i w)^2) :=
    Finset.sum_le_sum fun i _ => (hgPos _).2
  have hInitInt : Integrable (E 0) P :=
    hInitial.mono' hInitM.aestronglyMeasurable (ae_of_all P fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => (hgPos _).1)]
      exact hInitLe w)
  have hInit := integral_mono hInitInt hInitial hInitLe
  have hDrift (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ∀ᵐ w ∂P, w ∈ G s →
      (∑ i, (deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2)) ≤ K*E s w := by
    filter_upwards [hSafe] with w hw hGs
    obtain ⟨hPos,hGap,hFor,hFormula⟩ := hw s hs hGs
    have hd₁ (i : ι) := (hgExact (x s i w) (hPos i)).2.1
    have hd₂ (i : ι) := (hgExact (x s i w) (hPos i)).2.2
    have hv (i : ι) := (hgExact (x s i w) (hPos i)).1
    simp only [hd₁,hd₂,E,hv,hFormula]
    convert shortRange_positionEnergy_drift_le (fun i => x s i w) (fun i => force s i w)
      c hN hM σ hSym hGap hMask hFor using 1
    congr 1
    funext i
    ring
  have hMax := measure_shortRange_boundedWeightedPaths_prefixCrossing_le hB T G hG hOpen
    x (fun _ _ _ => 1) (fun _ _ _ => 0) r hxA (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) hrA hxC (ae_of_all P fun _ _ => continuous_const)
    (fun _ _ => continuous_const) hrC hg (fun z => (hgPos z).1) hD₁ hK hq
    hgB hg₁ hg₂ hg₃ (fun _ _ _ => by simpa only [abs_one] using hD₁)
    (ae_of_all P fun _ _ _ _ => by simpa only [abs_zero] using zero_le_one.trans hD₁)
    (hrB.mono fun _ hw i s hs => (hw i s hs).trans hDD)
    (fun _ _ _ _ _ => ae_of_all P fun _ => by simp only [sub_self,intervalIntegral.integral_zero]) hX
    (fun s hs => (hDrift s hs).mono fun _ hw hGs => by
      simpa only [one_mul,mul_zero,zero_add,one_pow,mul_one] using hw hGs)
  simp only [one_pow,mul_one] at hMax
  have hDom : ∀ᵐ w ∂P,
      w ∈ {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} →
      w ∈ {w | ∃ u ∈ Icc (0:ℝ) T, 1+R^2 < E u w ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} := by
    filter_upwards [hSafe] with w hw hW
    obtain ⟨u,hu,⟨i,hFar⟩,hPrefix⟩ := hW
    have hSq : R^2 < (x u i w)^2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hFar hR.le (by decide : 2 ≠ 0)
    refine ⟨u,hu,?_,hPrefix⟩
    calc
      1+R^2 < 1+(x u i w)^2 := add_lt_add_right hSq 1
      _ = g (x u i w) := (hgExact _ ((hw u hu (hPrefix u ⟨hu.1,le_rfl⟩)).1 i)).1.symm
      _ ≤ E u w := Finset.single_le_sum (f := fun j => g (x u j w))
        (fun j _ => (hgPos _).1) (Finset.mem_univ i)
  exact (measure_mono_ae hDom).trans (hMax.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInit (Real.exp_nonneg _)) hq.le)))

end LevyProbe
