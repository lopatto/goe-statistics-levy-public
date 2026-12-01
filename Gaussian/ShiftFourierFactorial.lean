module

public import Gaussian.ShiftFourierExpectation
public import Gaussian.ShiftFourierTest
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! First-coordinate Fourier amplitudes of the ordered distinct factorial observations in LSY. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- Keep the first coordinate and subtract it from every other coordinate. -/
def factorialRelativeCoordinates (k : ℕ) : (Fin (k + 1) → ℝ) ≃L[ℝ] ℝ × (Fin k → ℝ) :=
  ({ toFun := fun x => (x 0, fun i => x i.succ - x 0)
     invFun := fun y => Fin.cases y.1 (fun i => y.1 + y.2 i)
     left_inv := by
       intro x
       funext i
       refine Fin.cases rfl (fun j => ?_) i
       simp only [Fin.cases_succ]
       ring
     right_inv := by
       intro y
       apply Prod.ext
       · rfl
       · funext i
         simp
     map_add' := by
       intro x y
       apply Prod.ext
       · rfl
       · funext i
         simp only [Pi.add_apply, Prod.snd_add]
         ring
     map_smul' := by
       intro r x
       apply Prod.ext
       · rfl
       · funext i
         change r * x i.succ - r * x 0 = r * (x i.succ - x 0)
         ring } : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin k → ℝ)).toContinuousLinearEquiv

@[simp] theorem factorialRelativeCoordinates_apply {k : ℕ} (x : Fin (k + 1) → ℝ) :
    factorialRelativeCoordinates k x = (x 0, fun i => x i.succ - x 0) := rfl

/-- A common shift of the entire tuple moves exactly its first relative coordinate. -/
theorem factorialRelativeCoordinates_translate {k : ℕ} (x : Fin (k + 1) → ℝ) (a : ℝ) :
    factorialRelativeCoordinates k (fun i => x i + a) =
      ((factorialRelativeCoordinates k x).1 + a, (factorialRelativeCoordinates k x).2) := by
  simp only [factorialRelativeCoordinates_apply]
  congr 1
  funext i
  ring

/-- `universalityperturbation2`: the first-coordinate transform yields a common Fourier
amplitude for actual central ordered-distinct sums and every frequency cutoff of the test.
The constant depends only on the smooth compact test, not on the law, dimension or labels. -/
theorem exists_shiftFourier_factorialAmplitude_all_orders {k : ℕ} {Q : (Fin (k + 1) → ℝ) → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) :
    ∃ C ≥ 0, ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Finset (Fin (k + 1) ↪ Fin n)) (r : Ω → Fin n → ℝ) (ζ : Ω → ℝ),
      Measurable r → Measurable ζ →
      ∃ q : ℝ → ℂ, Integrable q ∧ (∀ ξ, ‖q ξ‖ ≤ (J.card : ℝ) * (C * (1 + ξ ^ 2)⁻¹)) ∧
        (∀ m ξ, (1 + |ξ| ^ m) * ‖q ξ‖ ≤ (J.card : ℝ) * D m) ∧
        (∀ s, (∫ x, ∑ j ∈ J, Q (fun i => r x (j i) + (s - ζ x)) ∂μ) = shiftFourierEval q s) ∧
        ∀ (χ : ℝ → ℂ), Measurable χ → (∀ ξ, ‖χ ξ‖ ≤ 1) → ∀ s,
          (∫ x, ∑ j ∈ J,
            shiftFourierEval (fun ξ => shiftPartialFourierTest (Q ∘ (factorialRelativeCoordinates k).symm)
              ξ (fun i => r x (j i.succ) - r x (j 0)) * χ ξ) (s + (r x (j 0) - ζ x)) ∂μ) =
            shiftFourierEval (fun ξ => q ξ * χ ξ) s := by
  let L := factorialRelativeCoordinates k
  let B := Q ∘ L.symm
  have hB : ContDiff ℝ ∞ B := hQ.comp L.symm.contDiff
  have hBC : HasCompactSupport B := hCompact.comp_homeomorph L.symm.toHomeomorph
  obtain ⟨C, hC, hWint, hW₀, hEnv⟩ := exists_integrable_shiftPartialFourierTest_envelope hB hBC
  have hDecay (m : ℕ) := exists_norm_shiftPartialFourierTest_decay_le hB hBC m
  choose D hD hDecay using hDecay
  refine ⟨C, hC, D, hD, ?_⟩
  intro n Ω _ μ _ J r ζ hr hζ
  let pos (j : Fin (k + 1) ↪ Fin n) (x : Ω) := r x (j 0) - ζ x
  let sep (j : Fin (k + 1) ↪ Fin n) (x : Ω) (i : Fin k) := r x (j i.succ) - r x (j 0)
  let W (ξ : ℝ) := C * (1 + ξ ^ 2)⁻¹
  let amp (j : Fin (k + 1) ↪ Fin n) (ξ : ℝ) (x : Ω) := shiftPartialFourierTest B ξ (sep j x)
  have hPos (j : Fin (k + 1) ↪ Fin n) : Measurable (pos j) :=
    ((measurable_pi_apply (j 0)).comp hr).sub hζ
  have hSep (j : Fin (k + 1) ↪ Fin n) : Measurable (sep j) :=
    Measurable.of_eval fun i => ((measurable_pi_apply (j i.succ)).comp hr).sub
      ((measurable_pi_apply (j 0)).comp hr)
  have hAmp (j : Fin (k + 1) ↪ Fin n) : Measurable (Function.uncurry (amp j)) :=
    (continuous_shiftPartialFourierTest hB.continuous hBC).measurable.comp
      (measurable_fst.prodMk ((hSep j).comp measurable_snd))
  let q (ξ : ℝ) := ∑ j ∈ J, ∫ x, shiftFourierPhase ξ (pos j x) * amp j ξ x ∂μ
  obtain ⟨hqi,hqB,hqEval⟩ := shiftFourierEval_integral_finsetSum μ J pos amp W
    (fun j _ => hPos j) (fun j _ => hAmp j) hWint hW₀ (fun j _ ξ x => hEnv ξ (sep j x))
  refine ⟨q, hqi, hqB, ?_, ?_, ?_⟩
  · intro m ξ
    let w := 1 + |ξ| ^ m
    have hw : 0 ≤ w := by unfold w; positivity
    have hPoint (j : Fin (k + 1) ↪ Fin n) :
        w * ‖∫ x, shiftFourierPhase ξ (pos j x) * amp j ξ x ∂μ‖ ≤ D m := by
      let f (x : Ω) := shiftFourierPhase ξ (pos j x) * amp j ξ x
      calc
        _ ≤ w * ∫ x, ‖f x‖ ∂μ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) hw
        _ = ∫ x, w * ‖f x‖ ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ _ : Ω, D m ∂μ := integral_mono_of_nonneg
          (ae_of_all _ fun _ => mul_nonneg hw (norm_nonneg _)) (integrable_const _)
          (ae_of_all _ fun x => by
            simpa only [w, f, norm_mul, norm_shiftFourierPhase, one_mul, amp] using hDecay m ξ (sep j x))
        _ = _ := by simp
    change w * ‖q ξ‖ ≤ (J.card : ℝ) * D m
    calc
      _ ≤ w * ∑ j ∈ J, ‖∫ x, shiftFourierPhase ξ (pos j x) * amp j ξ x ∂μ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
      _ = ∑ j ∈ J, w * ‖∫ x, shiftFourierPhase ξ (pos j x) * amp j ξ x ∂μ‖ := Finset.mul_sum ..
      _ ≤ ∑ _j ∈ J, D m := Finset.sum_le_sum fun j _ => hPoint j
      _ = _ := by simp
  · intro s
    rw [← hqEval s]
    apply integral_congr_ae
    refine ae_of_all _ fun x => Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun ξ => amp j ξ x) = (fun ξ => shiftPartialFourierTest B ξ (sep j x)) from rfl,
      shiftFourierEval_shiftPartialFourierTest hB hBC]
    let v (i : Fin (k + 1)) := r x (j i)
    have hL : L (fun i => r x (j i) + (s - ζ x)) = (s + pos j x, sep j x) := by
      change L (fun i => v i + (s - ζ x)) = _
      rw [show L = factorialRelativeCoordinates k from rfl, factorialRelativeCoordinates_translate]
      simp only [factorialRelativeCoordinates_apply, pos, sep, v]
      congr 1
      ring
    change Q (fun i => r x (j i) + (s - ζ x)) = Q (L.symm (s + pos j x, sep j x))
    rw [← hL, L.symm_apply_apply]
  · intro χ hχ hχB s
    let a (j : Fin (k + 1) ↪ Fin n) (ξ : ℝ) (x : Ω) := amp j ξ x * χ ξ
    have hAM (j : Fin (k + 1) ↪ Fin n) : Measurable (Function.uncurry (a j)) :=
      (hAmp j).mul (hχ.comp measurable_fst)
    have hAB (j : Fin (k + 1) ↪ Fin n) (ξ : ℝ) (x : Ω) : ‖a j ξ x‖ ≤ W ξ := by
      change ‖amp j ξ x * χ ξ‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hχB ξ)).trans (hEnv ξ (sep j x))
    obtain ⟨_, _, heval⟩ := shiftFourierEval_integral_finsetSum μ J pos a W
      (fun j _ => hPos j) (fun j _ => hAM j) hWint hW₀ (fun j _ ξ x => hAB j ξ x)
    change (∫ x, ∑ j ∈ J, shiftFourierEval (fun ξ => a j ξ x) (s + pos j x) ∂μ) = _
    rw [heval s]
    congr 1
    funext ξ
    unfold q a
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [← mul_assoc, integral_mul_const]

/-- `universalityperturbation2`: the first-coordinate transform yields a common Fourier
amplitude for actual central ordered-distinct sums and every frequency cutoff of the test.
The constant depends only on the smooth compact test, not on the law, dimension or labels. -/
theorem exists_shiftFourier_factorialAmplitude {k : ℕ} {Q : (Fin (k + 1) → ℝ) → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hCompact : HasCompactSupport Q) :
    ∃ C ≥ 0, ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Finset (Fin (k + 1) ↪ Fin n)) (r : Ω → Fin n → ℝ) (ζ : Ω → ℝ),
      Measurable r → Measurable ζ →
      ∃ q : ℝ → ℂ, Integrable q ∧ (∀ ξ, ‖q ξ‖ ≤ (J.card : ℝ) * (C * (1 + ξ ^ 2)⁻¹)) ∧
        (∀ s, (∫ x, ∑ j ∈ J, Q (fun i => r x (j i) + (s - ζ x)) ∂μ) = shiftFourierEval q s) ∧
        ∀ (χ : ℝ → ℂ), Measurable χ → (∀ ξ, ‖χ ξ‖ ≤ 1) → ∀ s,
          (∫ x, ∑ j ∈ J,
            shiftFourierEval (fun ξ => shiftPartialFourierTest (Q ∘ (factorialRelativeCoordinates k).symm)
              ξ (fun i => r x (j i.succ) - r x (j 0)) * χ ξ) (s + (r x (j 0) - ζ x)) ∂μ) =
            shiftFourierEval (fun ξ => q ξ * χ ξ) s := by
  obtain ⟨C, hC, _, _, h⟩ := exists_shiftFourier_factorialAmplitude_all_orders hQ hCompact
  refine ⟨C, hC, ?_⟩
  intro n Ω _ μ _ J r ζ hr hζ
  obtain ⟨q, hq, hB, _, hFull, hBand⟩ := h μ J r ζ hr hζ
  exact ⟨q, hq, hB, hFull, hBand⟩

end LevyProbe
