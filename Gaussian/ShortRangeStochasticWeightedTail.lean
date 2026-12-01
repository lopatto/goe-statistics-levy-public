module

public import Gaussian.ShortRangeWeightedInitialMask
public import Gaussian.ShortRangeItoExponentialDrift
public import Gaussian.ShortRangeExpWeightBounds
public import Gaussian.ShortRangeFiniteSpeedTail

/-! A stochastic finite-speed entry estimate on a single deterministic window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Interval NNReal ENNReal

namespace LevyProbe

/-- The actual exponential cutoff on a shortened stochastic evolution gives an entry tail
uniform over the duration of the window. Only the good-event weighted row and drift bounds
enter the constant. -/
theorem measure_shortRange_exponential_cutoff_entryTail_le {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r b : ℝ → ι → Ω → ℝ) (rate : ℝ → Ω → ι → ι → ℝ) (c : ι → ι → ℝ)
    (hx0 : ∀ i, Measurable[ℱ 0] (x 0 i)) (hf0 : ∀ i, Measurable[ℱ 0] (f 0 i))
    (hdA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (d s i)) (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hdC : ∀ w i, Continuous (fun s => d s i w)) (hrC : ∀ w i, Continuous (fun s => r s i w))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a₀ b₀ l₀ r₀ : ℝ}
    (hPlateL : ∀ x ≤ a₀, ψ x = l₀) (hPlateR : ∀ x ≥ b₀, ψ x = r₀)
    {σ N ν A C K H C₀ p δ : ℝ} (hN : 0 < N) (hσ : σ^2 = 2/N) (hν : 0 ≤ ν)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ)
    (hcSym : ∀ i j, c j i = c i j) (hc : ∀ i j, 0 ≤ c i j) (hRow : ∀ i, ∑ j, c i j ≤ C)
    (hψ₁ : ∀ x, |deriv ψ x| ≤ 1) (hψ₂ : ∀ x, |deriv (deriv ψ) x| ≤ K)
    (hDF : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      f s i w = f 0 i w + ∫ u in (0:ℝ)..s, d u i w)
    (hDX : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      x s i w = x 0 i w + σ*(B i s.toNNReal w-B i 0 w) + ∫ u in (0:ℝ)..s, r u i w)
    (hSafe : ∀ s ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, w ∈ G s →
      (∀ i j, rate s w i j = rate s w j i ∧ 0 ≤ rate s w i j) ∧
      (∀ i j, c i j / (N*(x s i w-x s j w)^2) ≤ rate s w i j) ∧
      (∀ i, d s i w = shortRangeGenerator (rate s w) (fun j => f s j w) i) ∧
      (∀ i, r s i w = (∑ j, c i j/(N*(x s i w-x s j w)))+b s i w) ∧
      (∀ i, |deriv ψ (x s i w)*b s i w| ≤ H) ∧
      ∀ i, ∑ j, rate s w i j * (Real.exp (ν*ψ (x s j w)/2)-Real.exp (ν*ψ (x s i w)/2))^2 /
        (Real.exp (ν*ψ (x s i w)/2)*Real.exp (ν*ψ (x s j w)/2)) ≤ A)
    (hInit : ∀ᵐ w ∂P, w ∈ G 0 → ∑ i, Real.exp (ν*ψ (x 0 i w))*(f 0 i w)^2 ≤ C₀)
    (i : ι) (hFar : ∀ s ∈ Icc 0 (T:ℝ), ∀ w ∈ G s, p ≤ ν*ψ (x s i w)) :
    let C₁ := A+(ν^2/2+ν*K/2)*(C/N)+ν*H+(ν^2+ν*K)/N
    P {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, δ < |f s i w|} ≤
      ENNReal.ofReal (Real.exp (C₁*(T:ℝ))*C₀/(Real.exp p*δ^2)) := by
  intro C₁
  let g (x : ℝ) := Real.exp (ν*ψ x)
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  obtain ⟨hg,M,hM,_,h₀,h₁,h₂,h₃⟩ := exists_shortRange_expWeight_bound hψ hPlateL hPlateR ν 0
  have hψ₂' : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hψD₀ : ContDiff ℝ 1 (deriv ψ) := ContDiff.deriv' (show ContDiff ℝ (1+1) ψ from hψ₂')
  have hψD : Differentiable ℝ (deriv ψ) := hψD₀.differentiable (by norm_num)
  have hSlope (x y : ℝ) : |deriv ψ x-deriv ψ y| ≤ K*|x-y| := abs_shortRange_weight_sub_le hψD hψ₂ x y
  have hDrift (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ∀ᵐ w ∂P, w ∈ G s →
      (∑ i, (2*g (x s i w)*f s i w*d s i w + (f s i w)^2*
        (deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))) ≤
      C₁*(∑ i, g (x s i w)*(f s i w)^2) := by
    filter_upwards [hSafe s hs] with w hw hG
    obtain ⟨hS,hLocal,hD,hR,hRest,hWeight⟩ := hw hG
    simp only [hD,hR,hσ]
    exact shortRange_weightedItoExponentialDrift_le (rate s w) c (fun j => x s j w)
      (fun j => f s j w) (fun j => b s j w) hψ₂' hN hν hK (fun a b => (hS a b).1)
      (fun a b => (hS a b).2) hcSym hc hRow hLocal hWeight
      (fun j => hψ₁ (x s j w)) (fun a b _ => hSlope (x s a w) (x s b w))
      (fun j => hψ₂ (x s j w)) hRest
  have hq : 0 < Real.exp p*δ^2 := by positivity
  have hMax := measure_shortRange_weightedPaths_safeCrossing_le_of_initial_bound hB hBC T G hG hOpen
    x f d r hx0 hf0 hdA hrA hdC hrC hg (fun _ => Real.exp_nonneg _) hM hC₁ hq hC₀ h₀ h₁ h₂ h₃ hDF hDX hInit hDrift
  exact measure_shortRange_entry_crossing_le_of_weightedEnergy G (fun s j w => g (x s j w)) f i hδ
    (fun _ _ _ => Real.exp_nonneg _) (fun s hs w hw => Real.exp_le_exp.mpr (hFar s hs w hw)) hMax

end LevyProbe
