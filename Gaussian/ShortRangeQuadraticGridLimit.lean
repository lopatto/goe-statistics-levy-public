module

public import Gaussian.ShortRangeQuadraticGrid
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

/-! Mean-square mesh control implies convergence in probability on good paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

/-- A vanishing sequence of expected nonnegative errors vanishes in probability. -/
theorem tendsto_measure_gt_of_integral_nonneg_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ) (hInt : ∀ m, Integrable (f m) P) (hPos : ∀ m, 0 ≤ᵐ[P] f m)
    (hLim : Tendsto (fun m => ∫ ω, f m ω ∂P) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => P {ω | ε < f m ω}) atTop (𝓝 0) := by
  let c := ENNReal.ofReal ε
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hUp : Tendsto (fun m => ENNReal.ofReal (∫ ω, f m ω ∂P)/c) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hLim
    have hInv : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc
    simpa only [Function.comp_apply,ENNReal.ofReal_zero,div_eq_mul_inv,zero_mul] using
      ENNReal.Tendsto.mul_const h (Or.inr hInv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp (fun _ => bot_le) fun m => ?_
  have hm : {ω | ε < f m ω} ⊆ {ω | c ≤ ENNReal.ofReal (f m ω)} := fun _ hω => ENNReal.ofReal_le_ofReal hω.le
  exact (measure_mono hm).trans (by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt m) (hPos m)]
    exact meas_ge_le_lintegral_div (hInt m).aemeasurable.ennreal_ofReal hc hct)

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The adaptive centered Gaussian quadratic correction vanishes on any
set where the original predictable weights admit a deterministic bound.
Predictable clipping provides the globally bounded square-integrable sum. -/
theorem tendsto_measure_good_shortRangeQuadraticGrid_gt_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : ℕ → Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℕ → ℝ≥0)
    (coeff noise : ℕ → ℕ → Ω → ι → ℝ) (steps : ℕ → ℕ) (time : ℕ → ℕ → ℝ)
    (mesh : ℕ → ℝ) {C T ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hMeshZero : Tendsto mesh atTop (𝓝 0)) (hMeshNN : ∀ m, 0 ≤ mesh m)
    (hStep : ∀ m j, (variance m j:ℝ) = time m (j+1)-time m j)
    (hMesh : ∀ m j, j < steps m → (variance m j:ℝ) ≤ mesh m)
    (hTime : ∀ m, time m (steps m)-time m 0 ≤ T)
    (hCoeff : ∀ m j, Measurable[ℱ m j] (coeff m j)) (hNoise : ∀ m j, Measurable[ℱ m (j+1)] (noise m j))
    (hLaw : ∀ m j, HasLaw (noise m j) (Measure.pi fun _ : ι => gaussianReal 0 (variance m j)) P)
    (hFresh : ∀ m j, Indep (ℱ m j) (MeasurableSpace.comap (noise m j) inferInstance) P)
    (good : Set Ω) (hBound : ∀ ω ∈ good, ∀ m j, j < steps m → ∀ i, |coeff m j ω i| ≤ C) :
    Tendsto (fun m => P (good ∩ {ω | ε < |∑ j ∈ Finset.range (steps m),
      weightedCenteredSquare (fun _ => variance m j) (coeff m j ω) (noise m j ω)|})) atTop (𝓝 0) := by
  let clipped (m j : ℕ) (ω : Ω) (i : ι) := max (-C) (min C (coeff m j ω i))
  let Y (m : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (steps m),
    weightedCenteredSquare (fun _ => variance m j) (clipped m j ω) (noise m j ω)
  let K := 2*(Fintype.card ι:ℝ)*C^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hClip (m j : ℕ) : Measurable[ℱ m j] (clipped m j) := by
    let _ : MeasurableSpace Ω := ℱ m j
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.max (measurable_const.min ((measurable_pi_apply i).comp (hCoeff m j)))
  have hClipB (m j : ℕ) (ω : Ω) (i : ι) : |clipped m j ω i| ≤ C := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (neg_nonpos.mpr hC |>.trans hC) (min_le_left _ _)⟩
  have hClipEq (ω : Ω) (hω : ω ∈ good) (m j : ℕ) (hj : j < steps m) : clipped m j ω = coeff m j ω := by
    funext i
    obtain ⟨hMin,hMax⟩ := abs_le.mp (hBound ω hω m j hj i)
    simp only [clipped,min_eq_right hMax,max_eq_right hMin]
  have hL (m : ℕ) : MemLp (Y m) 2 P ∧
      (∫ ω, (Y m ω)^2 ∂P) ≤ K*mesh m*(time m (steps m)-time m 0) :=
    integral_sq_shortRangeQuadraticGrid_le (ℱ m) (variance m) (clipped m) (noise m) (steps m) (time m)
      hC (hStep m) (hMesh m) (hClip m) (hNoise m) (hLaw m) (hFresh m) (fun j _ => hClipB m j)
  have hUpper : Tendsto (fun m => K*mesh m*T) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((hMeshZero.const_mul K).mul_const T)
  have hLim : Tendsto (fun m => ∫ ω, (Y m ω)^2 ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ => integral_nonneg fun _ => sq_nonneg _) fun m => ?_
    exact (hL m).2.trans (mul_le_mul_of_nonneg_left (hTime m) (mul_nonneg hK (hMeshNN m)))
  have hProb := tendsto_measure_gt_of_integral_nonneg_tendsto_zero P (fun m ω => (Y m ω)^2)
    (fun m => (hL m).1.integrable_sq) (fun _ => ae_of_all _ fun _ => sq_nonneg _) hLim
    (show 0 < ε^2 by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProb (fun _ => bot_le) fun m => ?_
  apply measure_mono
  rintro ω ⟨hω,hLarge⟩
  have hY : Y m ω = ∑ j ∈ Finset.range (steps m),
      weightedCenteredSquare (fun _ => variance m j) (coeff m j ω) (noise m j ω) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hClipEq ω hω m j (Finset.mem_range.mp hj)]
  simp only [mem_ofPred_eq] at hLarge ⊢
  rw [← hY] at hLarge
  exact (sq_lt_sq₀ hε.le (abs_nonneg _)).2 hLarge |>.trans_eq (sq_abs _)

end LevyProbe
