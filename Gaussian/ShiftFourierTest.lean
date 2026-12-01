module

public import Gaussian.ShiftFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The first-coordinate Fourier transform of a smooth compact factorial test. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace LevyProbe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transform a test in its first coordinate, leaving the relative coordinates fixed. -/
def shiftPartialFourierTest (Q : ℝ × E → ℂ) (ξ : ℝ) (w : E) : ℂ :=
  𝓕 (fun x => Q (x, w)) ξ

private theorem iteratedDeriv_shiftSlice {Q : ℝ × E → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (m : ℕ) (x : ℝ) (w : E) :
    iteratedDeriv m (fun t => Q (t, w)) x =
      iteratedFDeriv ℝ m Q (x, w) (fun _ => (1, 0)) := by
  let L := ContinuousLinearMap.inl ℝ ℝ E
  let G (p : ℝ × E) := Q (p + (0, w))
  have hG : ContDiff ℝ ∞ G := hQ.comp (contDiff_id.add contDiff_const)
  have hComp : (fun t : ℝ => Q (t, w)) = G ∘ L := by
    funext t
    simp [G, L]
  rw [iteratedDeriv_eq_iteratedFDeriv, hComp]
  rw [L.iteratedFDeriv_comp_right hG x (mod_cast le_top : (m : ℕ∞ω) ≤ ∞)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  dsimp only [G]
  rw [iteratedFDeriv_comp_add_right]
  simp [L]

private theorem exists_shiftSlice_support_bound {Q : ℝ × E → ℂ} (hCompact : HasCompactSupport Q) :
    ∃ R > 0, ∀ p ∈ tsupport Q, |p.1| ≤ R := by
  obtain ⟨R, hR, hRBound⟩ := hCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × E)
  refine ⟨R, hR, fun p hp => ?_⟩
  have hNorm : ‖p‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hRBound hp
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le p).trans hNorm

private theorem iteratedDeriv_shiftSlice_eq_zero {Q : ℝ × E → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (m : ℕ) (x : ℝ) (w : E) (hOut : (x, w) ∉ tsupport Q) :
    iteratedDeriv m (fun t => Q (t, w)) x = 0 := by
  rw [iteratedDeriv_shiftSlice hQ]
  have hZero : iteratedFDeriv ℝ m Q (x, w) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hOut (tsupport_iteratedFDeriv_subset m h))
  rw [hZero]
  rfl

private theorem exists_integrable_iteratedDeriv_shiftSlice {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) (m : ℕ) :
    ∃ C ≥ 0, ∀ w : E, Integrable (iteratedDeriv m (fun x => Q (x, w))) ∧
      ∫ x, ‖iteratedDeriv m (fun t => Q (t, w)) x‖ ≤ C := by
  obtain ⟨R, hR, hSupport⟩ := exists_shiftSlice_support_bound hCompact
  let I := Icc (-R) R
  let S := hCompact.toSchwartzMap hQ
  let B := SchwartzMap.seminorm ℝ 0 m S
  have hBnonneg : 0 ≤ B := (norm_nonneg _).trans
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ S m (0 : ℝ × E))
  have hB (x : ℝ) (w : E) : ‖iteratedDeriv m (fun t => Q (t, w)) x‖ ≤ B := by
    rw [iteratedDeriv_shiftSlice hQ]
    have h := (iteratedFDeriv ℝ m Q (x, w)).le_opNorm (fun _ => ((1 : ℝ), (0 : E)))
    simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, Finset.prod_const_one, mul_one] at h
    change ‖iteratedFDeriv ℝ m (S : ℝ × E → ℂ) (x, w) (fun _ => (1, 0))‖ ≤ _
    exact h.trans (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ S m (x, w))
  let C := (volume : Measure ℝ).real I * B
  refine ⟨C, mul_nonneg ENNReal.toReal_nonneg hBnonneg, fun w => ?_⟩
  let f := iteratedDeriv m (fun x => Q (x, w))
  have hCont : Continuous f :=
    (hQ.comp (contDiff_id.prodMk contDiff_const)).continuous_iteratedDeriv m (mod_cast le_top)
  have hz (x : ℝ) (hx : x ∉ I) : f x = 0 := by
    refine iteratedDeriv_shiftSlice_eq_zero hQ m x w (fun h => hx ?_)
    exact abs_le.mp (hSupport (x, w) h)
  have hComp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra hn; exact hx (hz x hn)) isClosed_Icc)
  have hf : Integrable f := hCont.integrable_of_hasCompactSupport hComp
  refine ⟨hf, ?_⟩
  change (∫ x, ‖f x‖) ≤ C
  have hOut : (∫ x in Iᶜ, ‖f x‖) = 0 := setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
    rw [hz x hx, norm_zero])
  rw [← integral_add_compl (show MeasurableSet I from measurableSet_Icc) hf.norm, hOut, add_zero]
  calc
    _ ≤ ∫ _ in I, B := setIntegral_mono_on hf.norm.integrableOn
      (integrableOn_const (isCompact_Icc : IsCompact I).measure_lt_top.ne) measurableSet_Icc (fun x _ => hB x w)
    _ = C := by rw [setIntegral_const, smul_eq_mul]

/-- `universalityperturbation2`: the partial Fourier transform of a smooth compact test has
arbitrary polynomial frequency decay, with one constant for all relative coordinates. -/
theorem exists_norm_shiftPartialFourierTest_decay_le {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) (m : ℕ) :
    ∃ C ≥ 0, ∀ ξ : ℝ, ∀ w : E, (1 + |ξ| ^ m) * ‖shiftPartialFourierTest Q ξ w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_integrable_iteratedDeriv_shiftSlice hQ hCompact 0
  obtain ⟨Cₘ, hCₘ, hm⟩ := exists_integrable_iteratedDeriv_shiftSlice hQ hCompact m
  refine ⟨C₀ + ((2 * Real.pi) ^ m)⁻¹ * Cₘ, by positivity, fun ξ w => ?_⟩
  have hSmooth : ContDiff ℝ m (fun x : ℝ => Q (x, w)) :=
    (hQ.comp (contDiff_id.prodMk contDiff_const)).of_le (mod_cast le_top)
  have hInt (d : ℕ) : Integrable (iteratedDeriv d (fun x : ℝ => Q (x, w))) :=
    let ⟨_, _, h⟩ := exists_integrable_iteratedDeriv_shiftSlice hQ hCompact d
    (h w).1
  have hBound := Real.one_add_pow_mul_norm_fourier_le hSmooth (fun k _ => hInt k) ξ
  refine hBound.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hm w).2 (by positivity)))
  simpa only [iteratedDeriv_zero, id_eq] using (h0 w).2

/-- Fourier cutoff in the first coordinate leaves the relative-coordinate support unchanged. -/
theorem shiftPartialFourierTest_eq_zero_of_notMem_projection {Q : ℝ × E → ℂ}
    {w : E} (hw : w ∉ Prod.snd '' tsupport Q) (ξ : ℝ) : shiftPartialFourierTest Q ξ w = 0 := by
  have hZero : (fun x => Q (x, w)) = 0 := by
    funext x
    exact image_eq_zero_of_notMem_tsupport (fun h => hw ⟨(x, w), h, rfl⟩)
  unfold shiftPartialFourierTest
  rw [hZero, Real.fourier_real_eq]
  simp

/-- `universalityperturbation2`: reconstruct the test from its partial Fourier amplitude. -/
theorem shiftFourierEval_shiftPartialFourierTest {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) (s : ℝ) (w : E) :
    shiftFourierEval (fun ξ => shiftPartialFourierTest Q ξ w) s = Q (s, w) := by
  let f (x : ℝ) := Q (x, w)
  have hCont : Continuous f := hQ.continuous.comp
    (show Continuous (fun x : ℝ => (x, w)) by fun_prop)
  obtain ⟨_, _, hInt⟩ := exists_integrable_iteratedDeriv_shiftSlice hQ hCompact 0
  have hf : Integrable f := by simpa only [f, iteratedDeriv_zero, id_eq] using (hInt w).1
  obtain ⟨C, hC, hDecay⟩ := exists_norm_shiftPartialFourierTest_decay_le hQ hCompact 2
  have hMeas : AEStronglyMeasurable (𝓕 f) volume := by
    apply Continuous.aestronglyMeasurable
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hFFT : Integrable (𝓕 f) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' hMeas (ae_of_all _ fun ξ => ?_)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + ξ^2), mul_comm, ← sq_abs ξ]
    exact hDecay ξ w
  rw [shiftFourierEval_eq_fourierInv, show (fun ξ => shiftPartialFourierTest Q ξ w) = 𝓕 f from rfl,
    hCont.fourierInv_fourier_eq hf hFFT]

/-- The partial Fourier transform is jointly continuous in frequency and the relative coordinates. -/
theorem continuous_shiftPartialFourierTest {Q : ℝ × E → ℂ} (hQ : Continuous Q)
    (hCompact : HasCompactSupport Q) : Continuous fun p : ℝ × E => shiftPartialFourierTest Q p.1 p.2 := by
  obtain ⟨R, hR, hSupp⟩ := exists_shiftSlice_support_bound hCompact
  obtain ⟨v, hMax⟩ := hQ.norm.exists_forall_ge_of_hasCompactSupport hCompact.norm
  let B := ‖Q v‖
  let I := Icc (-R) R
  let W := I.indicator (fun _ => B)
  have hW : Integrable W :=
    (integrableOn_const (isCompact_Icc : IsCompact I).measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hEq (p : ℝ × E) : shiftPartialFourierTest Q p.1 p.2 =
      ∫ x, shiftFourierPhase x (-p.1) * Q (x, p.2) := by
    symm
    change shiftFourierEval (fun x => Q (x, p.2)) (-p.1) = _
    rw [shiftFourierEval_eq_fourierInv, Real.fourierInv_eq_fourier_neg, neg_neg]
    rfl
  simp_rw [hEq]
  refine continuous_of_dominated (bound := W) ?_ ?_ hW ?_
  · intro p
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun x : ℝ => (x, -p.1)) by fun_prop)
    have hSlice := hQ.comp (show Continuous (fun x : ℝ => (x, p.2)) by fun_prop)
    exact (hPhase.mul hSlice).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun x => ?_
    change ‖shiftFourierPhase x (-p.1) * Q (x, p.2)‖ ≤ W x
    rw [norm_mul, norm_shiftFourierPhase, one_mul]
    by_cases hx : x ∈ I
    · simp only [W, indicator_of_mem hx]
      exact hMax (x, p.2)
    · have hZero : Q (x, p.2) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (abs_le.mp (hSupp _ h)))
      simp [W, hx, hZero]
  · refine ae_of_all _ fun x => ?_
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun p : ℝ × E => (x, -p.1)) by fun_prop)
    have hSlice := hQ.comp (show Continuous (fun p : ℝ × E => (x, p.2)) by fun_prop)
    exact hPhase.mul hSlice

/-- An integrable, nonnegative frequency envelope for the partial Fourier transform. -/
theorem exists_integrable_shiftPartialFourierTest_envelope {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) :
    ∃ C ≥ 0, let W := fun ξ : ℝ => C * (1 + ξ ^ 2)⁻¹
      Integrable W ∧ (∀ ξ, 0 ≤ W ξ) ∧ ∀ ξ w, ‖shiftPartialFourierTest Q ξ w‖ ≤ W ξ := by
  obtain ⟨C, hC, hDecay⟩ := exists_norm_shiftPartialFourierTest_decay_le hQ hCompact 2
  refine ⟨C, hC, integrable_inv_one_add_sq.const_mul C, fun _ => by positivity, fun ξ w => ?_⟩
  change ‖shiftPartialFourierTest Q ξ w‖ ≤ C * (1 + ξ ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2), mul_comm, ← sq_abs ξ]
  exact hDecay ξ w

end LevyProbe
