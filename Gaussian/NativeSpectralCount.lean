module

public import Gaussian.GOEInterlacing
public import Gaussian.Subordination
import Gaussian.SchurFluctuationAveragingNativeHighMoments
import Gaussian.WeakDiagonalCorridor
import Gaussian.GOEConditioning

/-! Uniform native spectral counts from the positive imaginary trace. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Each eigenvalue in a real interval of radius `η` contributes at least
`1/(2*η)` to the imaginary trace before normalization. -/
theorem spectralCount_le_im_traceResolvent {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (spectralCount x (E-η) (E+η) : ℝ) ≤ 2*η*(n : ℝ)*(traceResolvent x E η).im := by
  classical
  let J := Finset.univ.filter (fun i : Fin n => eigenvalue x i ∈ Icc (E-η) (E+η))
  let p := fun i : Fin n => η / ((eigenvalue x i-E)^2+η^2)
  have hp (i : Fin n) : 0 ≤ p i := by dsimp [p]; positivity
  have hden (i : Fin n) : 0 < (eigenvalue x i-E)^2+η^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)
  have hJ (i : Fin n) (hi : i ∈ J) : (1 : ℝ) ≤ (2*η)*p i := by
    have hI := (Finset.mem_filter.mp hi).2
    have habs : |eigenvalue x i-E| ≤ η := abs_le.mpr
      ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    dsimp only [p]
    rw [← mul_div_assoc, le_div_iff₀ (hden i)]
    nlinarith only [hsq]
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [spectralCount_eq_card_eigenvalue, traceResolvent_im_eq_sum]
  change (J.card : ℝ) ≤ 2*η*(n : ℝ)*((∑ i, p i)/(n : ℝ))
  rw [mul_assoc, mul_div_cancel₀ _ hnR]
  calc
    (J.card : ℝ) = ∑ i ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ J, (2*η)*p i := Finset.sum_le_sum hJ
    _ = (2*η)*∑ i ∈ J, p i := (Finset.mul_sum ..).symm
    _ ≤ (2*η)*∑ i, p i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ J) (fun i _ _ => hp i)) (by positivity)

/-- The imaginary trace is bounded by its comparison trace and the complex
trace discrepancy at the same point. -/
theorem im_traceResolvent_le_of_response {n : ℕ} (u x : UpperEntries n)
    (s E η A a : ℝ) (hA : (freeStieltjes u s E η).im ≤ A)
    (ha : ‖traceResolvent x E η-freeStieltjes u s E η‖ ≤ a) :
    (traceResolvent x E η).im ≤ A+a := by
  have h :=
    (le_abs_self (traceResolvent x E η-freeStieltjes u s E η).im).trans
      ((Complex.abs_im_le_norm _).trans ha)
  rw [Complex.sub_im] at h
  linarith

/-- `universalityperturbation2`: uniformly over the native energy and height
rectangle at one permitted deterministic time, the simultaneous interval
counts are bounded by the deterministic density scale plus the averaged
trace error. -/
theorem eventually_gaussianFrom_spectralCount_arbitraryPowerTail
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4)
    (hA : 1 < A) (hε : 0 < ε) (hq : 0 ≤ q) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {x | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
        ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          2*A*(n : ℝ)*η+2*W*(n : ℝ)^ε < (spectralCount x (E-η) (E+η) : ℝ)} ≤
        (n : ℝ)^(-q) := by
  intro H
  obtain ⟨W, hW, htrace⟩ :=
    eventually_gaussianFrom_traceResponse_arbitraryPowerTail hδ hδ₄ hA hε hq
  obtain ⟨n₀, hcorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨W, hW, ?_⟩
  filter_upwards [htrace, eventually_ge_atTop (max n₀ 1)] with n htrace hn
  intro u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  have hn₀ : 0 < n := (le_max_right n₀ 1).trans hn
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  have hc := hcorr n ((le_max_left _ _).trans hn) hn₀
    u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  apply (measureReal_mono _).trans (htrace u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag)
  rintro x ⟨E, hE, η, hη, hx⟩
  refine ⟨E, hE, η, hη, ?_⟩
  by_contra! h
  have hηpos : 0 < η := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _).trans_le hη.1
  have hNη : (n : ℝ)*η ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn₀) hηpos).ne'
  have hf := (hc.2.2 E η ⟨hE, hηpos, le_of_lt hηpos, hη.2⟩).2.1
  have him := im_traceResolvent_le_of_response u x s E η A _ hf h
  apply (not_lt_of_ge _ hx)
  calc
    (spectralCount x (E-η) (E+η) : ℝ)
        ≤ 2*η*(n : ℝ)*(traceResolvent x E η).im :=
          spectralCount_le_im_traceResolvent hn₀ x E hηpos
    _ ≤ 2*η*(n : ℝ)*(A+W*(n : ℝ)^ε/((n : ℝ)*η)) :=
          mul_le_mul_of_nonneg_left him (by positivity)
    _ = 2*A*(n : ℝ)*η+2*W*(n : ℝ)^ε := by
          field_simp [hNη]
          <;> ring

end LevyProbe
