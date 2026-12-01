module

public import Gaussian.InterpolationTraceLocalLaw
public import Gaussian.InterpolationTraceLargeHeight
import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! A single conditional trace event covers the initial time and both positive-height ranges. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- At zero variance time the actual conditional ensemble is the deterministic matrix. -/
theorem gaussianFrom_zero_eq_dirac {n : ℕ} (D : UpperEntries n) : gaussianFrom D 0 = Measure.dirac D := by
  have h : (fun (w : UpperEntries n) i => D i+Real.sqrt 0*w i) = fun _ => D := by
    funext w i
    simp
  rw [gaussianFrom,h,Measure.map_const,measure_univ,one_smul]

/-- The closed-time conditional interpolation local law, with the
high-height range attached to its microscopic corridor. -/
theorem eventually_gaussianFrom_traceResponse_interpolationReference_closedTime
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 2 ≤ A)
    (hε : 0 < ε) (hq : 0 ≤ q) (k : ℕ) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (D : UpperEntries n) (E₀ r s Y p : ℝ) (lo hi : Fin n) (path : ℝ → ℝ) (b L B U c : ℝ),
        0 ≤ p → p ≤ 1 → lo < hi → Measurable path →
        (∀ i j, i ≠ j → symmetricFill D i j = 0) →
        0 < r → r ≤ 1 → 0 ≤ s → s ≤ H^2/2 → 0 ≤ L → 0 ≤ b → 0 ≤ U → 0 < c →
        (n : ℝ)^(4*δ-1) ≤ H → H ≤ Y → Y ≤ (n : ℝ)^k →
        (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|) →
        (∀ i ∈ Icc lo hi, |symmetricFill D i i-path i| ≤ b) →
        b+L ≤ (n : ℝ)^(4*δ-1)/2 → s*B ≤ 1/4 → 4*(b+L)*U/(n : ℝ)^(4*δ-1) ≤ c/8 →
        1/A ≤ c/2 → U+c/2 ≤ A → 4*(b+L)*U ≤ (n : ℝ)^ε/(n : ℝ) →
        4*(b+L) ≤ H*((n : ℝ)^ε/(n : ℝ)) →
        let d := fun i => symmetricFill D i i
        let μ := interpolationReferenceMeasure p lo hi path d
        (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          c ≤ (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im) →
        (∀ E ∈ Icc (E₀-r/2) (E₀+r/2), ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ Real.sqrt s →
          (spectralMeasureStieltjes μ z).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ B) →
        (gaussianFrom D s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
          ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) Y,
            W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-
              freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ (n : ℝ)^(-q) := by
  intro H
  let Q := q+1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨W₀,hW₀,hLow⟩ :=
    eventually_gaussianFrom_traceResponse_interpolationReference_arbitraryPowerTail hδ hδ₄ hA hε hQ
  obtain ⟨W₁,hW₁,hHigh⟩ :=
    eventually_gaussianFrom_traceResponse_interpolationReference_largeHeight (q := Q) hH hε k
  let W := max 1 (max W₀ W₁)
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨W,hW,?_⟩
  filter_upwards [hLow,hHigh,eventually_ge_atTop (2 : ℕ)] with n hLow hHigh hn
  intro D E₀ r s Y p lo hi path b L B U c hp₀ hp₁ hh hPath hDiag hr hr₁ hs hSmall hL hb hU hc
    hηH hHY hY hLip hRanks hWidth hSmallB hError hAL hAU hSize hHSize d μ hLower hPole
  let η₀ := (n : ℝ)^(4*δ-1)
  let N : ℝ := n
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  have hη₀ : 0 < η₀ := Real.rpow_pos_of_pos hN _
  let J := Icc (E₀-r/2) (E₀+r/2)
  let G := gaussianFrom D s
  let _ : IsProbabilityMeasure G := gaussianFrom_probability D s
  let A₀ := {y : UpperEntries n | ∃ E ∈ J, ∃ η ∈ Icc η₀ H,
    W₀*N^ε/(N*η) < ‖traceResolvent y E η-freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖}
  let A₁ := {y : UpperEntries n | ∃ E ∈ J, ∃ η ∈ Icc H Y,
    W₁*N^ε/(N*η) < ‖traceResolvent y E η-freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖}
  rcases eq_or_lt_of_le hs with he | hs₀
  · subst s
    rw [gaussianFrom_zero_eq_dirac]
    have hD : D ∉ {y : UpperEntries n | ∃ E ∈ J, ∃ η ∈ Icc η₀ Y,
        W*N^ε/(N*η) < ‖traceResolvent y E η-freeSpectralMeasureStieltjes μ 0 ((E : ℂ)+(η : ℂ)*Complex.I)‖} := by
      rintro ⟨E,hE,η,hη,hFail⟩
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      have hz : z.im = η := by simp [z,Complex.mul_im]
      have hzr : z.re = E := by simp [z,Complex.mul_re]
      have hη' := hη₀.trans_le hη.1
      have hZ : 0 < z.im := hz.symm ▸ hη'
      have hB := norm_initialInterpolationTrace_sub_freeReference_le hp₀ hp₁ hh hPath d hL hLip hb hRanks hZ
        (by rw [hz]; exact hWidth.trans (div_le_div_of_nonneg_right hη.1 (by norm_num)))
      have hT := traceResolvent_eq_diagonalStieltjesVector D hDiag hZ
      rw [hz,hzr] at hT
      change W*N^ε/(N*η) < ‖traceResolvent D E η-freeSpectralMeasureStieltjes μ 0 z‖ at hFail
      rw [hT] at hFail
      have hIm := (hPole E hE z hZ (by simp [hzr])).1
      have hB' : ‖stieltjesVector d z-freeSpectralMeasureStieltjes μ 0 z‖ ≤ 1*N^ε/(N*η) := by
        rw [hz] at hB
        refine (hB.trans (mul_le_mul_of_nonneg_left hIm (by positivity))).trans ?_
        have hA : 2*(b+L)*U ≤ N^ε/N := by linarith only [hSize,mul_nonneg (add_nonneg hb hL) hU]
        exact (le_of_eq (by ring : (2*(b+L)/η)*U = (2*(b+L)*U)/η)).trans
          ((div_le_div_of_nonneg_right hA hη'.le).trans_eq (by ring))
      exact (not_lt_of_ge (hB'.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)))) hFail
    rw [Measure.real,Measure.dirac_apply,Set.indicator_of_notMem hD,ENNReal.toReal_zero]
    positivity
  have hLow : G.real A₀ ≤ N^(-Q) := hLow D E₀ r s p lo hi path b L B U c hp₀ hp₁ hh hPath hDiag hr hr₁
    hs₀ hSmall hL hb hU hc hLip hRanks hWidth hSmallB hError hAL hAU hSize hLower hPole
  have hHigh : G.real A₁ ≤ N^(-Q) := hHigh D s (E₀-r/2) (E₀+r/2) Y p lo hi path b L
    hp₀ hp₁ hh hPath hDiag hs₀ hSmall (by linarith only [hr]) (by linarith only [hr₁]) hHY hY hb hL
    hLip hRanks (hWidth.trans (div_le_div_of_nonneg_right hηH (by norm_num))) hHSize
  refine (measureReal_mono (s₂ := A₀ ∪ A₁) ?_).trans ((measureReal_union_le _ _).trans ?_)
  · rintro y ⟨E,hE,η,hη,hBad⟩
    have hη' := hη₀.trans_le hη.1
    have hThresh (K : ℝ) (hK : K ≤ W) : K*N^ε/(N*η) ≤ W*N^ε/(N*η) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
    rcases le_total η H with hL | hH
    · exact Or.inl ⟨E,hE,η,⟨hη.1,hL⟩,(hThresh W₀ ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hBad⟩
    · exact Or.inr ⟨E,hE,η,⟨hH,hη.2⟩,(hThresh W₁ ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hBad⟩
  refine (add_le_add hLow hHigh).trans ?_
  rw [show -Q = -q-1 by unfold Q; ring,Real.rpow_sub hN,Real.rpow_one,← add_div,div_le_iff₀ hN]
  have h := mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ N^(-q) by positivity)
  linarith only [h]

end LevyProbe
