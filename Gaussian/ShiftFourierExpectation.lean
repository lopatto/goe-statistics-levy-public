module

public import Gaussian.ShiftFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! Fourier amplitudes for expected sums over central ordered distinct tuples in LSY v4, §7.1. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: a finite expected sum of tests sharing a Fourier envelope
has a single inverse Fourier representation, with amplitude at most the number of tuples times
the envelope. The position, relative coordinates and reference shift may be dependent. -/
theorem shiftFourierEval_integral_finsetSum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Finset ι)
    (position : ι → Ω → ℝ) (amp : ι → ℝ → Ω → ℂ) (W : ℝ → ℝ)
    (hPos : ∀ j ∈ J, Measurable (position j))
    (hAmp : ∀ j ∈ J, Measurable (Function.uncurry (amp j)))
    (hW : Integrable W) (_hW₀ : ∀ ξ, 0 ≤ W ξ)
    (hEnv : ∀ j ∈ J, ∀ ξ ω, ‖amp j ξ ω‖ ≤ W ξ) :
    let q (ξ : ℝ) := ∑ j ∈ J, ∫ ω, shiftFourierPhase ξ (position j ω) * amp j ξ ω ∂μ
    Integrable q ∧ (∀ ξ, ‖q ξ‖ ≤ (J.card : ℝ) * W ξ) ∧
      ∀ s : ℝ, (∫ ω, ∑ j ∈ J, shiftFourierEval (fun ξ => amp j ξ ω) (s + position j ω) ∂μ) =
        shiftFourierEval q s := by
  intro q
  let f (s : ℝ) (j : ι) (ξ : ℝ) (ω : Ω) :=
    shiftFourierPhase ξ (s + position j ω) * amp j ξ ω
  have hFMeas (s : ℝ) (j : ι) (hj : j ∈ J) : Measurable (Function.uncurry (f s j)) := by
    have hPair : Measurable (fun p : ℝ × Ω => (p.1, s + position j p.2)) :=
      measurable_fst.prodMk (measurable_const.add ((hPos j hj).comp measurable_snd))
    exact (continuous_shiftFourierPhase.measurable.comp hPair).mul (hAmp j hj)
  have hFBound (s : ℝ) (j : ι) (hj : j ∈ J) (ξ : ℝ) (ω : Ω) :
      ‖f s j ξ ω‖ ≤ W ξ := by
    simpa only [f, norm_mul, norm_shiftFourierPhase, one_mul] using hEnv j hj ξ ω
  have hFInt (s : ℝ) (j : ι) (hj : j ∈ J) :
      Integrable (Function.uncurry (f s j)) (volume.prod μ) :=
    (hW.comp_fst μ).mono' (hFMeas s j hj).aestronglyMeasurable
      (ae_of_all _ fun p => hFBound s j hj p.1 p.2)
  let qj (j : ι) (ξ : ℝ) := ∫ ω, shiftFourierPhase ξ (position j ω) * amp j ξ ω ∂μ
  have hFZero (j : ι) (ξ : ℝ) (ω : Ω) : f 0 j ξ ω =
      shiftFourierPhase ξ (position j ω) * amp j ξ ω := by simp only [f, zero_add]
  have hqj (j : ι) (hj : j ∈ J) : Integrable (qj j) := by
    simpa only [qj, Function.uncurry, hFZero] using (hFInt 0 j hj).integral_prod_left
  have hqjBound (j : ι) (hj : j ∈ J) (ξ : ℝ) : ‖qj j ξ‖ ≤ W ξ := by
    have hi : Integrable (fun ω : Ω => W ξ) μ := integrable_const _
    have hMono := integral_mono_of_nonneg (ae_of_all μ fun _ => norm_nonneg (f 0 j ξ _)) hi
      (ae_of_all _ (hFBound 0 j hj ξ))
    have h := (norm_integral_le_integral_norm (f 0 j ξ) (μ := μ)).trans hMono
    simpa only [hFZero, qj, integral_const, probReal_univ, one_smul] using h
  have hq : Integrable q := integrable_finsetSum _ (fun j hj => hqj j hj)
  refine ⟨hq, fun ξ => ?_, fun s => ?_⟩
  · change ‖∑ j ∈ J, qj j ξ‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ J, W ξ := Finset.sum_le_sum (fun j hj => hqjBound j hj ξ)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPhaseIntegral (j : ι) (hj : j ∈ J) :
      Integrable (fun ξ => shiftFourierPhase ξ s * qj j ξ) := by
    have hP := continuous_shiftFourierPhase.comp
      (show Continuous (fun ξ : ℝ => (ξ, s)) by fun_prop)
    refine (hqj j hj).norm.mono' (hP.aestronglyMeasurable.mul (hqj j hj).aestronglyMeasurable) ?_
    exact ae_of_all _ fun ξ => by simp only [norm_mul, norm_shiftFourierPhase, one_mul, le_rfl]
  have hExpected (j : ι) (hj : j ∈ J) :
      Integrable (fun ω => shiftFourierEval (fun ξ => amp j ξ ω) (s + position j ω)) μ :=
    (hFInt s j hj).integral_prod_right
  have hOne (j : ι) (hj : j ∈ J) :
      (∫ ω, shiftFourierEval (fun ξ => amp j ξ ω) (s + position j ω) ∂μ) =
        ∫ ξ, shiftFourierPhase ξ s * qj j ξ := by
    unfold shiftFourierEval
    calc
      _ = ∫ ξ, ∫ ω, f s j ξ ω ∂μ := (integral_integral_swap (hFInt s j hj)).symm
      _ = _ := by
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        change (∫ ω, f s j ξ ω ∂μ) = shiftFourierPhase ξ s * qj j ξ
        dsimp only [qj]
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        change shiftFourierPhase ξ (s + position j ω) * amp j ξ ω =
          shiftFourierPhase ξ s * (shiftFourierPhase ξ (position j ω) * amp j ξ ω)
        unfold shiftFourierPhase
        rw [← mul_assoc, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
  rw [integral_finsetSum _ hExpected]
  rw [show shiftFourierEval q s = ∫ ξ, ∑ j ∈ J, shiftFourierPhase ξ s * qj j ξ by
    unfold shiftFourierEval; simp only [q, qj, Finset.mul_sum]]
  rw [integral_finsetSum _ hPhaseIntegral]
  exact Finset.sum_congr rfl hOne

end LevyProbe
