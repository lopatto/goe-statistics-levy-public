module

public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftDeletionAllHeights
public import Gaussian.DeformedShiftT1SolvedBound

/-! The actual T1 pointwise error on the original clipped native
contour, using the genuine phase and deletion variances. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- For a test with the measured deleted-phase variance, the actual
solved T1 covariance has the three native height envelopes on both signs. -/
theorem eventually_norm_deformedShiftT1SolvedResidual_le_native_contour
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ B : ℝ, (∀ x, |f x| ≤ B) →
        ∀ {q V : ℝ}, 0 < q → 0 ≤ V →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let Q := K+1
          let C₂ := 128*Q^2*(2*A+1)^2
          let C₃ := 64*Q^3*(A+2)
          let C₄ := 4*deformedShiftSchurMomentConstant A 4+2*Real.sqrt (deformedShiftSchurMomentConstant A 8)
          let μ := gaussianFrom u t
          (∀ i : Fin n,
            (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V/(N*q)) →
          ∀ (s : ℝ) (z : ℂ), z.re ∈ Icc (E₀-r/4) (E₀+r/4) →
            2*N^(4*δ-1) ≤ |z.im| → |z.im| ≤ H/2 →
            let a := |z.im|
            ‖deformedShiftT1SolvedResidual u t f s z‖ ≤
              (4*A/(b/2))*((2*A)*(Real.sqrt C/Real.sqrt (N*a^3)+
                |s| * Real.sqrt V*(K+4)/(a*Real.sqrt (N*q)))+
                (C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/(N*a^2)) := by
  intro H b
  obtain ⟨W,hW,D,hD,hEvents⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨C,hC,hDeletion⟩ := eventually_deformedShift_native_deletionTrace_ward_all_heights hδ hδ₄ hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  refine ⟨W,hW,C,hC,?_⟩
  filter_upwards [hEvents,hDeletion] with n hEvents hDeletion
  obtain ⟨hn,hE⟩ := hEvents
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf B hB q V hq hV N K Q C₂ C₃ C₄ μ hPhase
  obtain ⟨ht,G,hG,hProb,hContour⟩ := hE u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hUpper (s : ℝ) (z : ℂ) (hzE : z.re ∈ Icc (E₀-r/4) (E₀+r/4)) (hz : 0 < z.im)
      (hzLo : 2*N^(4*δ-1) ≤ |z.im|) (hzHi : |z.im| ≤ H/2) :
      let a := z.im
      ‖deformedShiftT1SolvedResidual u t f s z‖ ≤
        (4*A/(b/2))*((2*A)*(Real.sqrt C/Real.sqrt (N*a^3)+
          |s| * Real.sqrt V*(K+4)/(a*Real.sqrt (N*q)))+
          (C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/(N*a^2)) := by
    intro a
    have hAbs : |z.im| = a := abs_of_pos hz
    obtain ⟨ha,ha₁,hNa,hSize,hR,hRη,hClip,hWard,hFreeLo,hFreeHi,hResp,hStab,hP16,hMean,hLocal,hDlim,hElo,S,hSG⟩ :=
      hContour z hzE hzLo hzHi
    let L := a+t*(1/A)/2
    let R := min (a/2) (r/4)
    have ha₁' : a ≤ 1 := by simpa only [hAbs] using ha₁
    have hFrac : a/N ≤ 1 := (div_le_one hN).2 (ha₁'.trans hN₁)
    have hp16 : μ.real Gᶜ ≤ (a/N)^16 := by simpa only [hAbs] using hP16
    have hp (k : ℕ) (hk : k ≤ 16) : μ.real Gᶜ ≤ (a/N)^k :=
      hp16.trans (pow_le_pow_of_le_one (by positivity) hFrac hk)
    have hp₂ : μ.real Gᶜ ≤ 1/N^2 := by
      refine (hp 2 (by decide)).trans ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by simpa only [one_pow] using pow_le_pow_left₀ hz.le ha₁' 2) (by positivity)
    have hL : 0 < L := by unfold L; positivity
    have haL : a ≤ L := le_add_of_nonneg_right (by positivity)
    have hP₂ (i : Fin n) : μ.real (S i)ᶜ ≤ (a/L)^2 := by
      have h := (hSG i).2.2.1
      simp only [hAbs] at h
      exact h.trans (pow_le_pow_of_le_one (by positivity) ((div_le_one hL).2 haL) (by decide))
    let X := Real.sqrt C/Real.sqrt (N*a^3)+|s| * Real.sqrt V*(K+4)/(a*Real.sqrt (N*q))
    let x := X/N
    let m (w : UpperEntries n) := traceResolvent w z.re a
    let Rm := ∫ w, ‖m w-(∫ y, m y ∂μ)‖^2 ∂μ
    let i₀ : Fin n := ⟨0,hn⟩
    have hM : Real.sqrt Rm ≤ (K+4)/(N*a) := by
      simpa only [hAbs] using sqrt_integral_norm_sq_centered_traceResolvent_le_native u i₀ ht.le hz.ne'
        hK hG hp₂ (fun w hw => hLocal w hw i₀ z (mem_insert _ _))
    have hM₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2
    have hRm : 0 ≤ Rm := integral_nonneg fun _ => sq_nonneg _
    rw [Real.sq_sqrt hRm] at hM₂
    have hD' (i : Fin n) := hDeletion u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu z hzLo
      (Or.inl hzE) i
    have hx : 0 ≤ x := by unfold x X; positivity
    have hSqr (i : Fin n) : Real.sqrt (∫ w, ‖deformedShiftDeletionTrace i z w-
      (∫ y, deformedShiftDeletionTrace i z y ∂μ)‖^2 ∂μ)/N+
      |s| * Real.sqrt (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ)*Real.sqrt Rm ≤ x := by
      apply (le_div_iff₀ hN).2
      rw [mul_comm _ N]
      exact deformedShift_T1_deletionProfile_le hN hz hq hC.le hV hK
        (by simpa only [hAbs] using hD' i) (hPhase i) hM₂
    have hCircle (w : UpperEntries n) (hw : w ∈ G) (i : Fin n) (v : ℂ)
        (hv : v ∈ insert z (Metric.sphere z R)) :
        ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤ K/(N*|v.im|) := by
      apply hLocal w hw i v
      have h := insert_subset_insert (Metric.sphere_subset_closedBall : Metric.sphere z R ⊆ Metric.closedBall z R) hv
      simpa only [hAbs] using h
    have hSum := sum_norm_deformedShift_native_T1_siteErrors_le_of_radius hn u hu ht hz hA.le (zero_le_one.trans hA.le)
      hK ha₁' (by simpa only [hAbs] using hNa) (by simpa only [hAbs] using hSize) hFreeLo hFreeHi
      (by simpa only [hAbs] using hR) (by simpa only [hAbs] using hRη) (by simpa only [hAbs] using hClip)
      hG hCircle hf hB s hx S (fun i => (hSG i).1) (hp 8 (by decide))
      (by simpa only [hAbs] using hMean) hP₂
      (fun i w hw => by simpa only [hAbs] using ((hSG i).2.2.2 w hw).2) hSqr
    have h := norm_deformedShiftT1SolvedResidual_le_of_site_sum hn u t hf s hz (half_pos hb) hStab hSum
    refine h.trans_eq ?_
    have he : (2*A)*N*x = (2*A)*X := by unfold x; field_simp [hN.ne']
    rw [he]
    unfold X
    ring
  intro s z hzE hzLo hzHi a
  have hz : z.im ≠ 0 := abs_pos.mp ((mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).trans_le hzLo)
  rcases lt_or_gt_of_ne hz with h | h
  · have hCz := hUpper (-s) (conj z) (by simpa only [Complex.conj_re] using hzE)
      (by simpa only [Complex.conj_im,neg_pos] using h)
      (by simpa only [Complex.conj_im,abs_neg] using hzLo)
      (by simpa only [Complex.conj_im,abs_neg] using hzHi)
    have hh := deformedShiftT1SolvedResidual_conj u t hf s (z := conj z)
      (by simpa only [Complex.conj_im,neg_ne_zero] using hz)
    rw [Complex.conj_conj] at hh
    rw [hh,Complex.norm_conj]
    simpa only [a,Complex.conj_im,abs_of_neg h,abs_neg] using hCz
  · simpa only [a,abs_of_pos h] using hUpper s z hzE h hzLo hzHi

end LevyProbe
