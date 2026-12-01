module

public import Gaussian.DeformedShiftT2PhaseFullArea
public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftT2MomentScales

/-! The measured native Schur law supplies every site condition in
the actual T2 Taylor and reciprocal expansion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Uniform pointwise phase error on the actual upper native strip,
using exactly the measured deletion phase variance. -/
theorem eventually_norm_deformedShiftT2_native_phase_sub_fullArea_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∃ C > 0, ∃ Cₐ ≥ 1, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
          (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
          {B : ℝ}, (∀ x, |f x| ≤ B) → ∀ {e : ℝ}, 0 < e →
          (∀ y ∈ Ioo (-e) e, χ y = 1) → (∀ y, χ (-y) = χ y) →
        ∀ {V : ℝ}, 0 ≤ V →
          let μ := gaussianFrom u t
          (∀ i : Fin n, (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V) →
        ∀ (s : ℝ) (z : ℂ), 0 < z.im → z.re ∈ Icc (E₀-r/4) (E₀+r/4) →
          2*(n : ℝ)^(4*δ-1) ≤ z.im → z.im ≤ H/2 →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let a := z.im
          let L := a+t*(1/A)/2
          let F := deformedShiftSchurScale N t a
          let d := C*N^δ*F
          let α := Cₐ*(K+1)*F
          ‖deformedShiftT2PhaseCovarianceComplex μ f s z/(1-deformedShiftExpectedSchurResponse u t z)-
            deformedShiftT2SolvedFullArea u t f χ s z‖ ≤
            (((N*4*A)/L)*(4*s^2*d*V+6*|s| *Real.sqrt V*α^2/L)+
              N*(s^2*(2/a)*N^(-32:ℝ)*(V+(4*N*B)^2)))/(b/2) := by
  intro H b
  obtain ⟨W,hW,C,hC,hEvent⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  obtain ⟨Cₐ,Cᵦ,hCₐ,hCᵦ,hMom⟩ := exists_deformedShift_T2_native_moment_scales hA₀.le
  refine ⟨W,hW,C,hC,Cₐ,hCₐ,?_⟩
  filter_upwards [hEvent] with n hNEvents
  obtain ⟨hn,hEvent⟩ := hNEvents
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f χ hf hχ hfS hχS B hB e he hχ₁ heven V hV μ hPhase
  intro s z hz hzE hzLo hzHi N K a L F d α
  have hAbs : |z.im| = a := abs_of_pos hz
  obtain ⟨ht,G,hG,hProb,hLoop⟩ := hEvent u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨ha,ha₁,hNa,hKz,hR,hRη,hClip,hWardC,hFreeLo,hFreeHi,hResponse,hStab,hProbZ,hMean,hLocal,hD,hFloor,S,hS⟩ :=
    hLoop z hzE (by simpa only [hAbs] using hzLo) (by simpa only [hAbs] using hzHi)
  let R := min (|z.im|/2) (r/4)
  let P := 4*s^2*d*V+6*|s| *Real.sqrt V*α^2/L
  let T := s^2*(2/a)*N^(-32:ℝ)*(V+(4*N*B)^2)
  have hL : 0 < L := by unfold L a; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hα : 0 ≤ α := by unfold α F deformedShiftSchurScale a; positivity
  have hd : 0 ≤ d := by unfold d F deformedShiftSchurScale a; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hS₄ (i : Fin n) : μ.real (S i)ᶜ ≤ (a/L)^4 := by
    have hp : a ≤ L := le_add_of_nonneg_right (by positivity)
    have h := (hS i).2.2.1
    rw [hAbs] at h
    exact h.trans (pow_le_pow_of_le_one (by positivity) ((div_le_one hL).2 hp)
      (by decide : (4:ℕ) ≤ 8))
  have hMoments (i : Fin n) :=
    (hMom u hu i ht hz.ne' hK ha₁ hNa hKz hR hRη hWardC hFreeHi hG
      (fun w hw v hv => hLocal w hw i v (insert_subset_insert Metric.sphere_subset_closedBall hv)) hProbZ).1
  have hWard : (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n : ℝ) ≤ 4*A/L := by
    simpa only [hAbs,L,zero_add,pow_one,deformedShiftMeanSchurDenominator] using
      deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz.ne' (by positivity : 0 < 1/A) hK
        hFreeLo hFreeHi hG (fun w hw i => hLocal w hw i z (mem_insert _ _)) 0 hMean
  have hSite (i : Fin n) :=
    norm_deformedShiftT2_phase_sub_fullInner_site_le u hu i ht.le hz s
      hf hχ hfS hχS hB he hχ₁ heven (hS i).1 hd hL hα (by simpa only [hAbs] using hD)
      (fun w hw => by simpa only [hAbs] using ((hS i).2.2.2 w hw).2)
      (by simpa only [hAbs,L,deformedShiftMeanSchurDenominator] using hFloor i) (hS₄ i)
      (fun w hw => by simpa only [hAbs,d,F,deformedShiftMeanSchurDenominator] using ((hS i).2.2.2 w hw).1) (hPhase i)
      (by simpa only [hAbs,α,F,deformedShiftMeanSchurDenominator] using hMoments i 4 (by decide) (by decide))
      (by simpa only [hAbs,α,F,deformedShiftMeanSchurDenominator] using hMoments i 8 (by decide) (by decide))
  have hResult := norm_deformedShiftT2_solved_phase_sub_fullArea_le_of_site_bounds hn u t f χ s z
      hL (half_pos hb) hP hStab hWard (D := T) (fun i => ?_)
  exact hResult.trans_eq (by unfold P T; ring)
  refine (hSite i).trans (add_le_add le_rfl ?_)
  unfold T
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i).2.1 (by positivity)) (by positivity)

end LevyProbe
