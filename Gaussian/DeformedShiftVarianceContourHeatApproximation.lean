module

public import Gaussian.DeformedShiftVarianceContourCompactQuadrants
public import Gaussian.DeformedShiftVarianceContourGrowingHeatTest

/-! The actual compact physical heat test has the finite positive Hilbert
approximation on the native mesoscopic interval. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

theorem eventually_abs_deformedShiftVarianceContourHeatVariance_sub_Hilbert_le
    {δ A B_T : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hB_T : 0 < B_T)
    {density : ℝ≥0} (hρ : 0 < density) :
    let H₀ := 1/(16*A^2)
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r₀ η₀ t : ℝ),
      0 < r₀ → r₀ ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r₀ →
      RegularAt u E₀ r₀ η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r₀ →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ (time cutoff : ℝ≥0), 0 < time → time ≤ 1 → time ≤ cutoff →
        ∀ {r R q T ε : ℝ}, (time:ℝ) ≤ r → 1 ≤ R → 1 ≤ (density:ℝ)*R →
          0 < ε → ε ≤ time → ε ≤ H₀ →
          2*r/(density:ℝ)+t ≤ T → T ≤ B_T*t → T ≤ q → q < R →
          2*r/(density:ℝ)+8*Real.sqrt t ≤ q → Real.sqrt t ≤ R/4 →
          Icc (-q) q ⊆ Icc (E₀-r₀/2) (E₀+r₀/2) → (∀ j, |eigenvalue u j| ≤ R/4) →
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
          let g := goeShiftRawHeatProfileTest time density cutoff r
          let χ := scaledShiftCutoff R
          let V := deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R)
          let H := deformedShiftVarianceContourHilbertKernel (2*ε)
          |V-(1/Real.pi^2)*(∫ x in Icc (-T) T, g x*(∫ y in Icc (-T) T, deriv g y*H (x-y)))| ≤ C := by
  intro H₀
  obtain ⟨D,hD,n₀,hApprox⟩ := eventually_norm_deformedShiftVarianceContour_compact_quadrant_sub_pole_le hδ hA
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_variance_trace_bounds hρ
  let M := 1+B
  let L := 2*B
  let A₀ := (4*M+5*L)*L+M*(D+2*B_T)*L
  let B₀ := B^2+2*Real.pi*(B^2+B)
  let C := (1/(2*Real.pi^2))*(4*A₀+B₀)
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := by unfold L; positivity
  have hA₀ : 0 < A₀ := by unfold A₀; positivity
  have hB₀ : 0 < B₀ := by unfold B₀; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,n₀,?_⟩
  intro n hn hn₀ u E₀ r₀ η₀ t hr₀ hr₁ hη₀ hScale hReg ht₀ ht₁ hu
    time cutoff hTime hTime₁ hTimeCut r R q T ε hr hR₁ hρR hε hεt hε₀ hST hTT hTq hqR hGap hRem
    hWindow hSpec f g χ V H
  have hTime₀ : 0 < (time:ℝ) := hTime
  have hεt' : ε ≤ (time:ℝ) := hεt
  have hTimeReal₁ : (time:ℝ) ≤ 1 := hTime₁
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hεR := hεt'.trans (hTimeReal₁.trans hR₁)
  have ht : 0 < t := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
    exact (mul_pos (Real.rpow_pos_of_pos hn' _)
      ((Real.rpow_pos_of_pos hn' _).trans_le hη₀)).trans_le ht₀
  let S := 2*r/(density:ℝ)
  have hr' : 0 < r := hTime₀.trans_le hr
  have hS : 0 ≤ S := by unfold S; positivity
  have hT : 0 < T := (add_pos_of_nonneg_of_pos hS ht).trans_le hST
  have hq : 0 ≤ q := hT.le.trans hTq
  let a := -(3*R)
  let b := 3*R
  have ha : a ≤ -q := by unfold a; linarith only [hqR,hR]
  have hb : q ≤ b := by unfold b; linarith only [hqR,hR]
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
  have hχH : χ (2*R)=0 := scaledShiftCutoff_eq_zero hR
    (by rw [abs_of_pos (by positivity : 0 < 2*R)])
  have hχm : χ (-(2*R))=0 := scaledShiftCutoff_eq_zero hR
    (by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*R)])
  have hχPlus : χ ε=1 := scaledShiftCutoff_eq_one hR (by rwa [abs_of_pos hε])
  have hχMinus : χ (-ε)=1 := scaledShiftCutoff_eq_one hR (by rwa [abs_neg,abs_of_pos hε])
  have hεH : ε ≤ 2*R := hεR.trans (by linarith only [hR])
  obtain ⟨hf,hSup,hSup₁,hInter,hPlateau,hTrace⟩ := hTest time cutoff r R
    hTime hTime₁ hTimeCut hr hR hρR
  obtain ⟨hfa,hfa',hfa''⟩ := deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
    time density cutoff r (x:=a) hR (by unfold a; rw [abs_neg,abs_of_pos (by positivity : 0 < 3*R)]; linarith only [hR])
  obtain ⟨hfb,hfb',hfb''⟩ := deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
    time density cutoff r (x:=b) hR (by unfold b; rw [abs_of_pos (by positivity : 0 < 3*R)]; linarith only [hR])
  have hHeight (s : Bool) : |deformedShiftVarianceContourHeight ε s|=ε := by
    cases s <;> simp [deformedShiftVarianceContourHeight,abs_of_pos hε]
  have hAbs (y : ℝ) : |χ y| ≤ 1 := by
    have h := scaledShiftCutoff_mem_Icc R y
    change |scaledShiftCutoff R y| ≤ 1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hMeasures (s : Bool) := hTrace χ (deformedShiftVarianceContourHeight ε s)
    (hAbs _) (by rw [hHeight]; exact hεt')
  have hSupport (s : Bool) (y : ℝ) (_hy : y ∈ Icc a b)
      (hNz : helfferAlmostAnalytic (deriv f) χ y (deformedShiftVarianceContourHeight ε s)≠0) :
      |y|≤S ∨ R≤|y| := by
    rcases le_or_gt |y| S with h | h
    · exact Or.inl h
    · apply Or.inr
      by_contra hNear
      obtain ⟨h₁,h₂⟩ := hPlateau y h (lt_of_not_ge hNear)
      exact hNz (helfferAlmostAnalytic_deriv_eq_zero_of_plateau h₁ h₂ _)
  have hQuadrant (s q' : Bool) :
      ‖deformedShiftVarianceContourAreaPair f f χ
          (deformedShiftVarianceContourStrip a b ε (2*R) s)
          (deformedShiftVarianceContourStrip a b ε (2*R) q') (deformedShiftVarianceContourActual u t) -
        deformedShiftVarianceContourQuadrantPole f (deriv f) χ (-T) T ε s q'‖ ≤ A₀ := by
    have h := hApprox n hn hn₀ u E₀ r₀ η₀ t hr₀ hr₁ hη₀ hScale hReg ht₀ ht₁ hu
      (a:=a) (b:=b) (q:=q) (T:=T) (S:=S) (R:=R) ha hb hS hST hTq hqR hGap hRem hε hεH hε₀
      hWindow hSpec hM.le hL.le (hf.of_le (by simp)) hχ hfa hfa' hfa'' hfb hfb' hfb'' hχH hχm
      (fun s x _ => (hMeasures s).1 x) (fun s => (hMeasures s).2 a b) hSupport s q'
    refine h.trans ?_
    unfold A₀
    have hQ : 2*T/t ≤ 2*B_T := (div_le_iff₀ ht).mpr (by nlinarith only [hTT])
    gcongr
  have hHilbert := abs_deformedShiftVarianceContourVariance_sub_hilbert_le u t
    (hf.of_le (by simp)) hT.le hε hχPlus hχMinus zero_le_one
    (div_nonneg hB.le hTime₀.le) (fun x _ => hSup x) (fun x _ => hSup₁ x) hQuadrant
  let I₁ := ∫ x in Icc (-T) T, |deriv f x|
  let I₂ := ∫ x in Icc (-T) T, |deriv (deriv f) x|
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ => abs_nonneg _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ => abs_nonneg _
  have hErr : ε*I₁*I₂+(2*Real.pi*ε)*(B/(time:ℝ)*I₁+1*I₂) ≤ B₀ := by
    have h := hInter (-T) T
    calc
      _ ≤ ε*B*(B/(time:ℝ))+(2*Real.pi*ε)*(B/(time:ℝ)*B+1*(B/(time:ℝ))) := by
        gcongr
        · exact h.1
        · exact h.2
        · exact h.1
        · exact h.2
      _ = (ε/(time:ℝ))*B₀ := by unfold B₀; ring
      _ ≤ B₀ := mul_le_of_le_one_left hB₀.le ((div_le_one hTime₀).mpr hεt')
  have hEq (x : ℝ) (hx : x ∈ Icc (-T) T) : f x=g x ∧ deriv f x=deriv g x := by
    have h := deformedShiftGrowingRawHeatProfileTest_eventuallyEq_raw time density cutoff r hR
      (((abs_le.mpr hx).trans hTq).trans_lt hqR)
    exact ⟨h.eq_of_nhds,h.deriv_eq⟩
  have hSame : (∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y))) =
      ∫ x in Icc (-T) T, g x*(∫ y in Icc (-T) T, deriv g y*H (x-y)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) =
      g x*(∫ y in Icc (-T) T, deriv g y*H (x-y))
    rw [(hEq x hx).1]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change deriv f y*H (x-y)=deriv g y*H (x-y)
    rw [(hEq y hy).2]
  change |V-(1/Real.pi^2)*(∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)))| ≤
    (1/(2*Real.pi^2))*(4*A₀+ε*I₁*I₂+(2*Real.pi*ε)*(B/(time:ℝ)*I₁+1*I₂)) at hHilbert
  rw [hSame] at hHilbert
  refine hHilbert.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [hErr]

end LevyProbe
