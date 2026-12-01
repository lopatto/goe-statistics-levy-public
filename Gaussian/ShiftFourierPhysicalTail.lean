module

public import Gaussian.ShiftFourierTest
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform spatial tails of the compactly band-limited relative-coordinate
tests in LSY v4, (7.23), (7.29) and (7.30). -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform

namespace LevyProbe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverse transform of the partial Fourier amplitude with a compact frequency cutoff. -/
def shiftFourierBandEval (Q : ℝ × E → ℂ) (χ : ℝ → ℂ) (s : ℝ) (w : E) : ℂ :=
  shiftFourierEval (fun ξ => shiftPartialFourierTest Q ξ w * χ ξ) s

/-- Band limitation of the first variable preserves the support in the relative variables. -/
theorem shiftFourierBandEval_eq_zero_of_notMem_projection {Q : ℝ × E → ℂ} (χ : ℝ → ℂ)
    (s : ℝ) {w : E} (hw : w ∉ Prod.snd '' tsupport Q) : shiftFourierBandEval Q χ s w = 0 := by
  simp [shiftFourierBandEval, shiftFourierEval, shiftPartialFourierTest_eq_zero_of_notMem_projection hw]

omit [NormedSpace ℝ E] in
private theorem shiftSlice_hasCompactSupport {Q : ℝ × E → ℂ} (hQ : HasCompactSupport Q)
    (w : E) : HasCompactSupport (fun x : ℝ => Q (x, w)) := by
  have hK : IsCompact (Prod.fst '' tsupport Q) := hQ.image continuous_fst
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  exact ⟨(x, w), subset_closure hx, rfl⟩

omit [NormedSpace ℝ E] in
private theorem integrable_pow_shiftSlice {Q : ℝ × E → ℂ} (hQ : Continuous Q)
    (hCompact : HasCompactSupport Q) (w : E) (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j • Q (x, w)) := by
  have hSlice : Continuous (fun x : ℝ => Q (x, w)) := hQ.comp (continuous_id.prodMk continuous_const)
  have hSupp : HasCompactSupport ((fun x : ℝ => x ^ j) • (fun x : ℝ => Q (x, w))) :=
    (shiftSlice_hasCompactSupport hCompact w).smul_left
  exact ((continuous_id.pow j).smul hSlice).integrable_of_hasCompactSupport hSupp

omit [NormedSpace ℝ E] in
private theorem contDiff_shiftPartialFourierTest_frequency {Q : ℝ × E → ℂ}
    (hQ : Continuous Q) (hCompact : HasCompactSupport Q) (w : E) :
    ContDiff ℝ ∞ (fun ξ => shiftPartialFourierTest Q ξ w) := by
  change ContDiff ℝ ∞ (𝓕 (fun x : ℝ => Q (x, w)))
  apply Real.contDiff_fourier
  intro j _
  simpa only [norm_smul, norm_pow] using (integrable_pow_shiftSlice hQ hCompact w j).norm

/-- The frequency derivatives of the partial Fourier amplitude are uniformly
bounded in frequency and in the relative variables. -/
theorem exists_norm_iteratedDeriv_shiftPartialFourierTest_le {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) (j : ℕ) :
    ∃ C ≥ 0, ∀ ξ w, ‖iteratedDeriv j (fun ζ => shiftPartialFourierTest Q ζ w) ξ‖ ≤ C := by
  let P (p : ℝ × E) := (-2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ)) ^ j
  let G := P • Q
  have hG : ContDiff ℝ ∞ G := by
    have hReal : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul hReal).pow j).smul hQ
  have hGS : HasCompactSupport G := hCompact.smul_left
  obtain ⟨C, hC, hBound⟩ := exists_norm_shiftPartialFourierTest_decay_le hG hGS 0
  refine ⟨C, hC, fun ξ w => ?_⟩
  change ‖(iteratedDeriv j (𝓕 (fun x : ℝ => Q (x, w)))) ξ‖ ≤ C
  rw [Real.iteratedDeriv_fourier (N := ⊤)
    (fun m _ => integrable_pow_shiftSlice hQ.continuous hCompact w m) le_top]
  have h : ‖shiftPartialFourierTest G ξ w‖ ≤ C := by
    have h' := hBound ξ w
    simp only [pow_zero] at h'
    linarith only [h', norm_nonneg (shiftPartialFourierTest G ξ w)]
  exact h

private theorem tsupport_iteratedDeriv_subset_self {f : ℝ → ℂ} (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans hj

private theorem exists_integrable_deriv_shiftFourierBand {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ) (m : ℕ) :
    ∃ C ≥ 0, ∀ w, Integrable (iteratedDeriv m (fun ξ => shiftPartialFourierTest Q ξ w * χ ξ)) ∧
      ∫ ξ, ‖iteratedDeriv m (fun t => shiftPartialFourierTest Q t w * χ t) ξ‖ ≤ C := by
  have hA (j : ℕ) := exists_norm_iteratedDeriv_shiftPartialFourierTest_le hQ hCompact j
  choose A hA₀ hA using hA
  have hB (j : ℕ) : ∃ B ≥ 0, ∀ ξ, ‖iteratedDeriv j χ ξ‖ ≤ B := by
    have hComp : HasCompactSupport (iteratedDeriv j χ) :=
      hχCompact.of_isClosed_subset isClosed_closure (tsupport_iteratedDeriv_subset_self j)
    obtain ⟨B, hBound⟩ := hComp.exists_bound_of_continuous
      (hχ.continuous_iteratedDeriv j (mod_cast le_top))
    exact ⟨B, (norm_nonneg _).trans (hBound 0), hBound⟩
  choose B hB₀ hB using hB
  obtain ⟨R, hR, hSupp⟩ := hχCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let I := Icc (-R) R
  let C := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * B (m - j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA₀ j)) (hB₀ (m - j))
  refine ⟨(volume : Measure ℝ).real I * C, mul_nonneg ENNReal.toReal_nonneg hC, fun w => ?_⟩
  let f (ξ : ℝ) := shiftPartialFourierTest Q ξ w * χ ξ
  have hSmooth := contDiff_shiftPartialFourierTest_frequency hQ.continuous hCompact w
  have hF : ContDiff ℝ ∞ f := hSmooth.mul hχ
  have hFS : HasCompactSupport f := hχCompact.mul_left
  have hDS : HasCompactSupport (iteratedDeriv m f) :=
    hFS.of_isClosed_subset isClosed_closure (tsupport_iteratedDeriv_subset_self m)
  have hInt : Integrable (iteratedDeriv m f) :=
    (hF.continuous_iteratedDeriv m (mod_cast le_top)).integrable_of_hasCompactSupport hDS
  refine ⟨hInt, ?_⟩
  have hPoint (ξ : ℝ) : ‖iteratedDeriv m f ξ‖ ≤ C := by
    rw [show f = (fun ξ => shiftPartialFourierTest Q ξ w) * χ from rfl,
      iteratedDeriv_mul ((hSmooth.of_le (mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).contDiffAt)
        ((hχ.of_le (mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).contDiffAt)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA j ξ w) (Nat.cast_nonneg _))
      (hB (m - j) ξ) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA₀ j))
  have hZero (ξ : ℝ) (hξ : ξ ∉ I) : iteratedDeriv m f ξ = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hχξ : ξ ∈ tsupport χ := tsupport_mul_subset_right (tsupport_iteratedDeriv_subset_self m h)
    have hNorm : |ξ| ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hSupp hχξ
    exact hξ (abs_le.mp hNorm)
  change (∫ ξ, ‖iteratedDeriv m f ξ‖) ≤ _
  have hOut : (∫ ξ in Iᶜ, ‖iteratedDeriv m f ξ‖) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun ξ hξ => by rw [hZero ξ hξ, norm_zero])
  rw [← integral_add_compl (show MeasurableSet I from measurableSet_Icc) hInt.norm, hOut, add_zero]
  calc
    _ ≤ ∫ _ in I, C := setIntegral_mono_on hInt.norm.integrableOn
      (integrableOn_const (isCompact_Icc : IsCompact I).measure_lt_top.ne) measurableSet_Icc (fun ξ _ => hPoint ξ)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- `universalityperturbation2`: the compact frequency cutoff yields
arbitrary polynomial decay in the physical first coordinate, uniformly in
the relative coordinates. -/
theorem exists_norm_shiftFourierBandEval_decay_le {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ) (m : ℕ) :
    ∃ C ≥ 0, ∀ s w, (1 + |s| ^ m) * ‖shiftFourierBandEval Q χ s w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_integrable_deriv_shiftFourierBand hQ hCompact hχ hχCompact 0
  obtain ⟨Cₘ, hCₘ, hm⟩ := exists_integrable_deriv_shiftFourierBand hQ hCompact hχ hχCompact m
  refine ⟨C₀ + ((2 * Real.pi) ^ m)⁻¹ * Cₘ, by positivity, fun s w => ?_⟩
  let f (ξ : ℝ) := shiftPartialFourierTest Q ξ w * χ ξ
  have hF : ContDiff ℝ m f :=
    ((contDiff_shiftPartialFourierTest_frequency hQ.continuous hCompact w).mul hχ).of_le (mod_cast le_top)
  have hInt (j : ℕ) : Integrable (iteratedDeriv j f) := by
    obtain ⟨_, _, h⟩ := exists_integrable_deriv_shiftFourierBand hQ hCompact hχ hχCompact j
    exact (h w).1
  have h := Real.one_add_pow_mul_norm_fourier_le hF (fun j _ => hInt j) (-s)
  change (1 + |s| ^ m) * ‖shiftFourierEval f s‖ ≤ _
  rw [shiftFourierEval_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
  rw [abs_neg] at h
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hm w).2 (by positivity)))
  simpa only [iteratedDeriv_zero, id_eq] using (h0 w).2

/-- The band-limited test is jointly continuous in the translated and relative coordinates. -/
theorem continuous_shiftFourierBandEval {Q : ℝ × E → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hχCompact : HasCompactSupport χ) :
    Continuous (fun p : ℝ × E => shiftFourierBandEval Q χ p.1 p.2) := by
  obtain ⟨C, hC, hWInt, hW₀, hBound⟩ := exists_integrable_shiftPartialFourierTest_envelope hQ hCompact
  obtain ⟨B, hB⟩ := hχCompact.exists_bound_of_continuous hχ
  let W (ξ : ℝ) := C * (1 + ξ ^ 2)⁻¹
  have hAmp := continuous_shiftPartialFourierTest hQ.continuous hCompact
  unfold shiftFourierBandEval shiftFourierEval
  refine continuous_of_dominated (bound := fun ξ => W ξ * B) ?_ ?_ (hWInt.mul_const B) ?_
  · intro p
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun ξ : ℝ => (ξ, p.1)) by fun_prop)
    have hSlice := hAmp.comp (show Continuous (fun ξ : ℝ => (ξ, p.2)) by fun_prop)
    exact (hPhase.mul (hSlice.mul hχ)).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun ξ => ?_
    rw [norm_mul, norm_shiftFourierPhase, one_mul, norm_mul]
    exact mul_le_mul (hBound ξ p.2) (hB ξ) (norm_nonneg _) (hW₀ ξ)
  · refine ae_of_all _ fun ξ => ?_
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun p : ℝ × E => (ξ, p.1)) by fun_prop)
    have hSlice := hAmp.comp (show Continuous (fun p : ℝ × E => (ξ, p.2)) by fun_prop)
    exact hPhase.mul (hSlice.mul continuous_const)

end LevyProbe
