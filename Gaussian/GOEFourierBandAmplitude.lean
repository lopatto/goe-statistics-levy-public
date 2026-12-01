module

public import Gaussian.GOEFourierBandComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Size of the central ordered-distinct label set and the corresponding
Fourier-amplitude norm used in the shift characteristic-function comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- A central width `w` has at most `2w+1` possible labels for each marked coordinate. -/
theorem card_goeCentralLabelTuples_le (n k w : ℕ) :
    (goeCentralLabelTuples n k w).card ≤ (2 * w + 1) ^ (k + 1) := by
  let A := (Finset.univ : Finset (Fin n)).filter fun i => n / 2 ≤ i.val + w ∧ i.val ≤ n / 2 + w
  let J := goeCentralLabelTuples n k w
  have hA (a : ↥A) : n / 2 ≤ a.val.val + w ∧ a.val.val ≤ n / 2 + w := by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using a.property
  let f (a : ↥A) : Fin (2 * w + 1) := ⟨a.val.val - (n / 2 - w), by have := hA a; omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have hEq := congrArg Fin.val h
    change a.val.val - (n / 2 - w) = b.val.val - (n / 2 - w) at hEq
    apply Subtype.ext
    apply Fin.ext
    have := hA a
    have := hA b
    omega
  have hCardA : A.card ≤ 2 * w + 1 := by simpa using Fintype.card_le_of_injective f hf
  have hJ (r : ↥J) (i : Fin (k + 1)) : r.val i ∈ A := by
    have h : ∀ i : Fin (k + 1), n / 2 ≤ (r.val i).val + w ∧ (r.val i).val ≤ n / 2 + w := by
      simpa only [J, goeCentralLabelTuples, Finset.mem_filter, Finset.mem_univ, true_and] using r.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩
  let g (r : ↥J) (i : Fin (k + 1)) : ↥A := ⟨r.val i, hJ r i⟩
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (congrFun h i)
  have hCardJ : J.card ≤ A.card ^ (k + 1) := by simpa using Fintype.card_le_of_injective g hg
  exact hCardJ.trans (Nat.pow_le_pow_left hCardA _)

/-- The exact central tuple count after rounding a positive power width down. -/
theorem cast_card_goeCentralLabelTuples_le {n k : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ) :
    ((goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊).card : ℝ) ≤
      (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ ((k + 1 : ℕ) * δ) := by
  let u := (n : ℝ) ^ δ
  let w := ⌊u⌋₊
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hU : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn) hδ
  have hW : (w : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hCard : ((goeCentralLabelTuples n k w).card : ℝ) ≤ (2 * (w : ℝ) + 1) ^ (k + 1) := by
    exact_mod_cast card_goeCentralLabelTuples_le n k w
  refine hCard.trans ((pow_le_pow_left₀ (by positivity) (show 2 * (w : ℝ) + 1 ≤ 3 * u by linarith) _).trans_eq ?_)
  rw [mul_pow]
  congr 1
  unfold u
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, mul_comm δ]

/-- An all-order pointwise Fourier envelope gives an integrated tail by
retaining the integrable inverse-square factor outside the frequency window. -/
theorem integral_norm_compl_Icc_le_of_shiftFourier_decay {q : ℝ → ℂ} (hq : Integrable q)
    (m : ℕ) {A D : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hDecay : ∀ x, (1 + |x| ^ (m + 2)) * ‖q x‖ ≤ D) :
    (∫ x in (Icc (-A) A)ᶜ, ‖q x‖) ≤
      2 * D / A ^ m * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
  let S := (Icc (-A) A)ᶜ
  let I (x : ℝ) := (1 + x ^ 2)⁻¹
  let B := 2 * D / A ^ m
  have hA₀ : 0 < A := (by norm_num : (0 : ℝ) < 1).trans_le hA
  have hB : 0 ≤ B := by unfold B; positivity
  have hI : Integrable I := integrable_inv_one_add_sq
  have hW : Integrable (fun x => B * I x) := hI.const_mul B
  have hBound (x : ℝ) (hx : x ∈ S) : ‖q x‖ ≤ B * I x := by
    have hxA : A ≤ |x| := by
      by_contra! h
      exact hx (abs_le.mp h.le)
    have hx₁ : 1 ≤ |x| := hA.trans hxA
    have hx₂ : 1 ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx₁ 2
      simpa only [one_pow, sq_abs] using h
    have hDen : A ^ m * (1 + x ^ 2) ≤ 2 * (1 + |x| ^ (m + 2)) := by
      calc
        _ ≤ |x| ^ m * (1 + x ^ 2) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hA₀.le hxA _) (by positivity)
        _ ≤ |x| ^ m * (2 * x ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hx₂]) (by positivity)
        _ = 2 * |x| ^ (m + 2) := by rw [pow_add, sq_abs]; ring
        _ ≤ _ := by linarith
    change ‖q x‖ ≤ (2 * D / A ^ m) * (1 + x ^ 2)⁻¹
    rw [← div_eq_mul_inv, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hDen (norm_nonneg (q x))
    have h' := mul_le_mul_of_nonneg_left (hDecay x) (by norm_num : 0 ≤ (2 : ℝ))
    nlinarith only [h, h']
  have hMeas : MeasurableSet S := measurableSet_Icc.compl
  change (∫ x in S, ‖q x‖) ≤ B * ∫ x, I x
  calc
    _ ≤ ∫ x in S, B * I x := setIntegral_mono_on hq.norm.integrableOn hW.integrableOn hMeas hBound
    _ ≤ ∫ x, B * I x := setIntegral_le_integral hW (ae_of_all _ fun _ => by positivity)
    _ = _ := integral_const_mul _ _

/-- The same central factorial amplitude represents the original and
band-limited tests, with `L¹` norm of order `n^((k+1)*δ)`. -/
theorem exists_shiftFourier_centralLabelAmplitude_with_spectral_tail {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {Q : (Fin (k + 1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hC : HasCompactSupport Q) :
    ∃ C ≥ 0, ∃ T : ℕ → ℝ, (∀ m, 0 ≤ T m) ∧ ∀ {n : ℕ}, 0 < n → ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (r : Ω → Fin n → ℝ) (ζ : Ω → ℝ), Measurable r → Measurable ζ →
      let J := goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊
      ∃ q : ℝ → ℂ, Integrable q ∧ (∫ ξ, ‖q ξ‖) ≤ C * (n : ℝ) ^ ((k + 1 : ℕ) * δ) ∧
        (∀ m (A : ℝ), 1 ≤ A → (∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖) ≤
          T m * (n : ℝ) ^ ((k + 1 : ℕ) * δ) / A ^ m) ∧
        (∀ s, (∫ x, ∑ j ∈ J, Q (fun i => r x (j i) + (s - ζ x)) ∂μ) = shiftFourierEval q s) ∧
        ∀ χ : ℝ → ℂ, Measurable χ → (∀ ξ, ‖χ ξ‖ ≤ 1) → ∀ s,
          (∫ x, ∑ j ∈ J, goeFourierBandTupleTest Q χ (fun i => r x (j i) + (s - ζ x)) ∂μ) =
            shiftFourierEval (fun ξ => q ξ * χ ξ) s := by
  obtain ⟨B, hB, D, hD, hAmplitude⟩ := exists_shiftFourier_factorialAmplitude_all_orders hQ hC
  let I := ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let T (m : ℕ) := 2 * (3 : ℝ) ^ (k + 1) * D (m + 2) * I
  refine ⟨(3 : ℝ) ^ (k + 1) * B * I, by positivity, T, fun m => ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by positivity) (hD (m + 2))) hI
  · intro n hn Ω _ μ _ r ζ hr hζ J
    obtain ⟨q, hq, hPoint, hDecay, hFull, hBand⟩ := hAmplitude μ J r ζ hr hζ
    refine ⟨q, hq, ?_, ?_, hFull, ?_⟩
    · have hBound : (∫ ξ, ‖q ξ‖) ≤ (J.card : ℝ) * (B * I) := by
        have h := integral_mono hq.norm ((integrable_inv_one_add_sq.const_mul B).const_mul (J.card : ℝ)) hPoint
        rw [integral_const_mul, integral_const_mul] at h
        exact h
      refine hBound.trans ((mul_le_mul_of_nonneg_right
        (cast_card_goeCentralLabelTuples_le (k := k) hn hδ) (mul_nonneg hB hI)).trans_eq ?_)
      ring
    · intro m A hA
      let E := (J.card : ℝ) * D (m + 2)
      have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (hD _)
      refine (integral_norm_compl_Icc_le_of_shiftFourier_decay hq m hA hE (hDecay (m + 2))).trans ?_
      have hCard := cast_card_goeCentralLabelTuples_le (k := k) hn hδ
      have hE' : E ≤ ((3 : ℝ) ^ (k + 1) * (n : ℝ) ^ ((k + 1 : ℕ) * δ)) * D (m + 2) :=
        mul_le_mul_of_nonneg_right hCard (hD _)
      have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans hA
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE' (by norm_num)) (pow_nonneg hA₀ _)) hI).trans_eq ?_
      unfold T
      ring
    · intro χ hχ hχB s
      rw [← hBand χ hχ hχB s]
      apply integral_congr_ae
      refine ae_of_all _ fun x => Finset.sum_congr rfl fun j _ => ?_
      let v (i : Fin (k + 1)) := r x (j i)
      have hArg : factorialRelativeCoordinates k (fun i => r x (j i) + (s - ζ x)) =
          (s + (r x (j 0) - ζ x), fun i => r x (j i.succ) - r x (j 0)) := by
        change factorialRelativeCoordinates k (fun i => v i + (s - ζ x)) = _
        rw [factorialRelativeCoordinates_translate, factorialRelativeCoordinates_apply]
        congr 1
        unfold v
        ring
      unfold goeFourierBandTupleTest
      rw [hArg]
      rfl

/-- The same central factorial amplitude represents the original and
band-limited tests, with `L¹` norm of order `n^((k+1)*δ)`. -/
theorem exists_shiftFourier_centralLabelAmplitude {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {Q : (Fin (k + 1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hC : HasCompactSupport Q) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (r : Ω → Fin n → ℝ) (ζ : Ω → ℝ), Measurable r → Measurable ζ →
      let J := goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊
      ∃ q : ℝ → ℂ, Integrable q ∧ (∫ ξ, ‖q ξ‖) ≤ C * (n : ℝ) ^ ((k + 1 : ℕ) * δ) ∧
        (∀ s, (∫ x, ∑ j ∈ J, Q (fun i => r x (j i) + (s - ζ x)) ∂μ) = shiftFourierEval q s) ∧
        ∀ χ : ℝ → ℂ, Measurable χ → (∀ ξ, ‖χ ξ‖ ≤ 1) → ∀ s,
          (∫ x, ∑ j ∈ J, goeFourierBandTupleTest Q χ (fun i => r x (j i) + (s - ζ x)) ∂μ) =
            shiftFourierEval (fun ξ => q ξ * χ ξ) s := by
  obtain ⟨C, hC₀, _, _, h⟩ := exists_shiftFourier_centralLabelAmplitude_with_spectral_tail hδ hQ hC
  refine ⟨C, hC₀, ?_⟩
  intro n hn Ω _ μ _ r ζ hr hζ J
  obtain ⟨q, hq, hNorm, _, hFull, hBand⟩ := h hn μ r ζ hr hζ
  exact ⟨q, hq, hNorm, hFull, hBand⟩

end LevyProbe
