module

public import Gaussian.DeformedShiftT1NativeContourPointwise
public import Gaussian.DeformedShiftHolomorphicLoop
public import Gaussian.DeformedShiftT1PairedContour
public import Gaussian.DeformedShiftT1NativeClockPower
public import Gaussian.DeformedShiftT1CentralContourCoefficients
public import Gaussian.DeformedShiftRaisedContourHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The solved T1 error integrates to a negative power on the actual central rectangles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal

namespace LevyProbe

set_option maxHeartbeats 600000 in
/-- The genuine central T1 error is small on both the positive and
paired central strips at the original inverse-compressed clock. The
pointwise error and open holomorphic chart both come from the same
native Gaussian loop estimates. -/
theorem exists_eventually_deformedShiftT1_central_contours_le_above_floor
    {δ ω₁ σ A B V : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hω : 0 < ω₁)
    (hδω : 4*δ < ω₁) (hFreq : σ+δ < ω₁/2) (hA : 1 < A) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell₀ := 2*N^(4*δ-1)
      let h := 1/(32*A^2)
      0 < ell₀ ∧ ell₀ ≤ q ∧
      ∀ ell : ℝ, ell₀ ≤ ell → ell ≤ q →
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f χ : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 χ → (∀ y, χ (-y) = χ y) →
        (∀ x, |f x| ≤ B) → q ≤ h →
        let a := E₀-r/4
        let b := E₀+r/4
        (deriv f a = 0) → (deriv f b = 0) →
        (∀ y ∈ [[ell,h]], χ y = 1) → (∀ y ∈ [[ell,h]], deriv χ y = 0) →
        (∫ x in a..b, |deriv f x|) ≤ B → (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q →
        let μ := gaussianFrom u t
        (∀ i : Fin n, (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V/(N*q)) →
        ∀ s : ℝ, |s| ≤ N^σ →
        let F := deformedShiftT1SolvedResidual u t f s
        ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ N^(-c) ∧
        ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))+
          (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ N^(-c) := by
  let H : ℝ := 1/(16*A^2)
  let b₀ : ℝ := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  let C₄ : ℝ := 4*deformedShiftSchurMomentConstant A 4+2*Real.sqrt (deformedShiftSchurMomentConstant A 8)
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  have hA₀ := zero_lt_one.trans hA
  have hC₄ : 0 ≤ C₄ := by
    unfold C₄
    have h := (deformedShiftSchurMomentConstant_pos hA₀.le 4).le
    positivity
  obtain ⟨W,hW,C,hC,hPoint⟩ := eventually_norm_deformedShiftT1SolvedResidual_le_native_contour hδ hδ₄ hA
  obtain ⟨_,_,_,_,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨A₁,A₂,A₃,hA₁,hA₂,hA₃,hCoeff⟩ := exists_deformedShiftT1_central_contour_coefficients
    (C:=C) (V:=V) hA₀.le hb₀ hW.le hC₄
  obtain ⟨c,hc,hPow⟩ := exists_eventually_deformedShiftT1_nativePreimage_contour_power
    hδ.le hω hδω hFreq hB hA₁ hA₂ hA₃
  refine ⟨c,hc,?_⟩
  filter_upwards [hPoint,hLoop,hPow] with n hPoint hLoop hPow
  intro N M q ell₀ h
  obtain ⟨hEll₀,hEll₀Q,hPow⟩ := hPow
  refine ⟨hEll₀,hEll₀Q,?_⟩
  intro ell hLower hEllQ
  have hEll := hEll₀.trans_le hLower
  have hq := hEll.trans_le hEllQ
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f χ hf hχ hEven hSup hQh a b ha hb hFlat hFlat' hL₁ hL₂ μ hPhase s hs F
  have hab : a ≤ b := by unfold a b; linarith only [hr]
  have hEllh := hEllQ.trans hQh
  have hHEq : h = H/2 := by unfold h H; ring
  have hH₁ : h ≤ 1 := by
    unfold h
    exact (div_le_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  obtain ⟨hn,hLoop⟩ := hLoop
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  obtain ⟨ht,G,hG,hProb,hLoop⟩ := hLoop u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  let S : Set ℂ := {z | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  have hCoordinates (x y : ℝ) (hx : x ∈ [[a,b]]) (hy : y ∈ [[ell,h]]) :
      let z := (x:ℂ)+(y:ℂ)*Complex.I
      z.re ∈ Icc a b ∧ ell ≤ |z.im| ∧ |z.im| ≤ H/2 ∧ z.im = y := by
    intro z
    rw [uIcc_of_le hab] at hx
    rw [uIcc_of_le hEllh] at hy
    have hIm : z.im = y := by simp [z,Complex.mul_im]
    have hRe : z.re = x := by simp [z,Complex.mul_re]
    rw [hRe,hIm,abs_of_pos (hEll.trans_le hy.1),← hHEq]
    exact ⟨hx,hy.1,hy.2,rfl⟩
  have hRect (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      (x:ℂ)+(y:ℂ)*Complex.I ∈ S := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    obtain ⟨hRe,hLow,hHigh,hIm⟩ := hCoordinates x y hx hy
    have hW := hLoop z hRe (hLower.trans hLow) hHigh
    obtain ⟨ha₀,ha₁,hNa,hK,hR,hRη,hClip,hWard,hFlow,hFup,hResp,hStab,_⟩ := hW
    exact ⟨abs_pos.mp ha₀,norm_pos_iff.mp ((half_pos hb₀).trans_le hStab)⟩
  have hHol (r : ℝ) : DifferentiableOn ℂ (deformedShiftT1SolvedResidual u t f r) S :=
    differentiableOn_deformedShift_T1_solvedResidual u hu ht.le hf.continuous.measurable r
  let K := W*N^δ+2
  let Q := K+1
  let C₂ := 128*Q^2*(2*A+1)^2
  let C₃ := 64*Q^3*(A+2)
  let L := 4*A/(b₀/2)
  let D₂ := L*(C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)
  let D₃ := (L*(2*A)*Real.sqrt V*(K+4))*|s|
  have hD₂ : 0 ≤ D₂ := by unfold D₂ L C₂ C₃ Q K; positivity
  have hD₃ : 0 ≤ D₃ := by unfold D₃ L K; positivity
  obtain ⟨hA₁',hD₂',hD₃'⟩ := hCoeff hN₁ hδ.le
  have hD₃'' : D₃ ≤ A₃*|s| * N^δ :=
    (mul_le_mul_of_nonneg_right hD₃' (abs_nonneg s)).trans_eq (by ring)
  have hPoint' (frequency : ℝ) (hSign : frequency ∈ ({s,-s} : Set ℝ)) (x : ℝ) (hx : x ∈ [[a,b]])
      (y : ℝ) (hy : y ∈ [[ell,h]]) :
      ‖deformedShiftT1SolvedResidual u t f frequency ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        A₁/Real.sqrt (N*y^3)+D₂/(N*y^2)+D₃/(y*Real.sqrt (N*q)) := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    obtain ⟨hRe,hLow,hHigh,hIm⟩ := hCoordinates x y hx hy
    have hy₀ : 0 < y := by
      rw [uIcc_of_le hEllh] at hy
      exact hEll.trans_le hy.1
    have hyAbs : |z.im| = y := by rw [hIm,abs_of_pos hy₀]
    have hPoint₀ := hPoint u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
      f hf.continuous.measurable B hSup hq hV hPhase frequency z hRe (hLower.trans hLow) hHigh
    rw [hyAbs] at hPoint₀
    have hAbs : |frequency| = |s| := by
      simp only [mem_insert_iff,mem_singleton_iff] at hSign
      rcases hSign with rfl | rfl
      · rfl
      · exact abs_neg s
    rw [hAbs] at hPoint₀
    refine hPoint₀.trans_eq ?_
    rw [← hA₁']
    unfold D₂ D₃ L
    ring
  let T := B*(6*A₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*D₂/(N*q)+
    (Real.log (h/q)+3)*D₃/Real.sqrt (N*q))
  have hP₀ := hPow h s A₁ D₂ D₃ hQh hH₁ hs hA₁ hD₂ hD₃ le_rfl hD₂' hD₃''
  have hP : 2*B*(6*A₁/Real.sqrt (N*q)+(Real.log (q/ell)+3)*D₂/(N*q)
      +(Real.log (h/q)+3)*D₃/Real.sqrt (N*q)) ≤ N^(-c) :=
    (deformedShiftT1_contour_envelope_lower_height_antitone hN hEll₀ hLower hEllQ hB hD₂).trans hP₀
  have hPos := norm_integral_deformedShiftT1_positive_contour_le hf hχ hab hEll hEllQ hQh hN hB hA₁ hD₂ hD₃
    ha hb hFlat hFlat' hL₁ hL₂ hS hRect (hHol s) (hPoint' s (by simp))
  have hT : 0 ≤ T := (norm_nonneg _).trans hPos
  have hTwice : T ≤ 2*T := by linarith only [hT]
  refine ⟨hPos.trans (hTwice.trans ?_),?_⟩
  · exact (show 2*T = _ by unfold T; ring).le.trans hP
  · exact (norm_integral_deformedShiftT1_paired_contour_le u t s hf hχ hEven hab hEll hEllQ hQh
      hN hB hA₁ hD₂ hD₃ ha hb hFlat hFlat' hL₁ hL₂ hS hRect (fun r _ => hHol r) hPoint').trans hP

/-- The positive and paired central strips starting at the local-law floor. -/
theorem exists_eventually_deformedShiftT1_central_contours_le
    {δ ω₁ σ A B V : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hω : 0 < ω₁)
    (hδω : 4*δ < ω₁) (hFreq : σ+δ < ω₁/2) (hA : 1 < A) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell := 2*N^(4*δ-1)
      let h := 1/(32*A^2)
      0 < ell ∧ ell ≤ q ∧
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f χ : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 χ → (∀ y, χ (-y) = χ y) →
        (∀ x, |f x| ≤ B) → q ≤ h →
        let a := E₀-r/4
        let b := E₀+r/4
        (deriv f a = 0) → (deriv f b = 0) →
        (∀ y ∈ [[ell,h]], χ y = 1) → (∀ y ∈ [[ell,h]], deriv χ y = 0) →
        (∫ x in a..b, |deriv f x|) ≤ B → (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q →
        let μ := gaussianFrom u t
        (∀ i : Fin n, (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V/(N*q)) →
        ∀ s : ℝ, |s| ≤ N^σ →
        let F := deformedShiftT1SolvedResidual u t f s
        ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ N^(-c) ∧
        ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))+
          (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F ((x:ℂ)+(y:ℂ)*Complex.I))‖ ≤ N^(-c) := by
  obtain ⟨c,hc,h⟩ := exists_eventually_deformedShiftT1_central_contours_le_above_floor
    hδ hδ₄ hω hδω hFreq hA hB hV
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro N M q ell h
  obtain ⟨he,hq,ht⟩ := hn
  exact ⟨he,hq,ht ell le_rfl hq⟩

end LevyProbe
