module

public import Gaussian.GOEFourierBandLipschitz
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform Fourier-band comparison on an actual common good event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- A common translation cancels in the coordinatewise gap. Integrating
the localized Lipschitz bound and the bounded test on the exceptional
event gives the error for the same finite set of ordered rank tuples. -/
theorem norm_integral_shiftedBand_sub_le_of_ae_row_bound
    {n k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x y : Ω → Fin n → ℝ} (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {shift : Ω → ℝ} (hShift : AEMeasurable shift μ) (J : Finset (Fin k ↪ Fin n))
    {F : (Fin k → ℝ) → E} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {B c : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (hc : 0 ≤ c)
    {good : Set Ω} (hGood : MeasurableSet good)
    (hRow : ∀ᵐ w ∂μ.restrict good, ∀ j ∈ J, ∀ i, |x w (j i)-y w (j i)| ≤ c) :
    ‖(∫ w, ∑ j ∈ J, F (fun i => x w (j i)+shift w) ∂μ)-
      (∫ w, ∑ j ∈ J, F (fun i => y w (j i)+shift w) ∂μ)‖ ≤
      (J.card:ℝ)*((L:ℝ)*c+2*B*μ.real goodᶜ) := by
  let X (w : Ω) (j : Fin k ↪ Fin n) := F (fun i => x w (j i)+shift w)
  let Y (w : Ω) (j : Fin k ↪ Fin n) := F (fun i => y w (j i)+shift w)
  let a := (J.card:ℝ)*(L:ℝ)*c
  let C := (J.card:ℝ)*2*B
  have hA : 0 ≤ a := by dsimp only [a]; positivity
  have hTerm {z : Ω → Fin n → ℝ} (hz : AEMeasurable z μ) (j : Fin k ↪ Fin n) :
      Integrable (fun w => F (fun i => z w (j i)+shift w)) μ := by
    have hZ : AEMeasurable (fun w i => z w (j i)+shift w) μ :=
      AEMeasurable.of_eval fun i => ((measurable_pi_apply (j i)).comp_aemeasurable hz).add hShift
    exact (integrable_const (μ := μ) B).mono'
      (hLip.continuous.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable hZ)
      (ae_of_all _ fun w => hB _)
  have hX : Integrable (fun w => ∑ j ∈ J, X w j) μ :=
    integrable_finsetSum _ fun j _ => hTerm hx j
  have hY : Integrable (fun w => ∑ j ∈ J, Y w j) μ :=
    integrable_finsetSum _ fun j _ => hTerm hy j
  have hPoint : ∀ᵐ w ∂μ,
      ‖(∑ j ∈ J, X w j)-(∑ j ∈ J, Y w j)‖ ≤ a+goodᶜ.indicator (fun _ => C) w := by
    filter_upwards [(ae_restrict_iff'₀ hGood.nullMeasurableSet).mp hRow] with w hw
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    by_cases hg : w ∈ good
    · rw [indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using hg),add_zero]
      calc
        _ ≤ ∑ _j ∈ J, (L:ℝ)*c := Finset.sum_le_sum fun j hj => by
          have hDiff : ‖(fun i => x w (j i)+shift w)-(fun i => y w (j i)+shift w)‖ ≤ c := by
            apply (pi_norm_le_iff_of_nonneg hc).2
            intro i
            change ‖(x w (j i)+shift w)-(y w (j i)+shift w)‖ ≤ c
            rw [add_sub_add_right_eq_sub,Real.norm_eq_abs]
            exact hw hg j hj i
          have hSlope := hLip.dist_le_mul
            (fun i => x w (j i)+shift w) (fun i => y w (j i)+shift w)
          rw [dist_eq_norm,dist_eq_norm] at hSlope
          exact hSlope.trans (mul_le_mul_of_nonneg_left hDiff L.coe_nonneg)
        _ = a := by rw [Finset.sum_const,nsmul_eq_mul]; dsimp only [a]; ring
    · rw [indicator_of_mem (show w ∈ goodᶜ from hg)]
      calc
        _ ≤ ∑ _j ∈ J, 2*B := Finset.sum_le_sum fun j _ =>
          (norm_sub_le _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (by ring))
        _ = C := by rw [Finset.sum_const,nsmul_eq_mul]; dsimp only [C]; ring
        _ ≤ _ := le_add_of_nonneg_left hA
  have hBad : Integrable (goodᶜ.indicator (fun _ => C)) μ :=
    (integrable_const C).indicator hGood.compl
  change ‖(∫ w, ∑ j ∈ J, X w j ∂μ)-(∫ w, ∑ j ∈ J, Y w j ∂μ)‖ ≤ _
  rw [← integral_sub hX hY]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hX.sub hY).norm ((integrable_const a).add hBad) hPoint).trans_eq ?_)
  change (∫ w, a+goodᶜ.indicator (fun _ => C) w ∂μ) = _
  rw [integral_add (integrable_const a) hBad, integral_indicator_const _ hGood.compl, smul_eq_mul]
  simp only [integral_const,probReal_univ,one_smul]
  dsimp only [a,C]
  ring

/-- An order-zero Fourier envelope bounds the band-limited test uniformly
over all rank tuples and common translations. -/
theorem exists_norm_goeFourierBandTupleTest_le {k : ℕ}
    {Q : (Fin (k+1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQcompact : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ) :
    ∃ B ≥ 0, ∀ v, ‖goeFourierBandTupleTest Q χ v‖ ≤ B := by
  let L := factorialRelativeCoordinates k
  let P := Q ∘ L.symm
  have hP : ContDiff ℝ ∞ P := hQ.comp L.symm.contDiff
  have hCompact : HasCompactSupport P := hQcompact.comp_homeomorph L.symm.toHomeomorph
  obtain ⟨B,hB,hBound⟩ := exists_norm_shiftFourierBandEval_decay_le hP hCompact hχ hχcompact 0
  refine ⟨B,hB,fun v => ?_⟩
  have h := hBound (L v).1 (L v).2
  change ‖shiftFourierBandEval P χ (L v).1 (L v).2‖ ≤ B
  simp only [pow_zero] at h
  linarith only [norm_nonneg (shiftFourierBandEval P χ (L v).1 (L v).2),h]

end LevyProbe
