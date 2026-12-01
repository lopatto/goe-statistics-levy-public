module

public import Gaussian.LSYDeformedNativeRaisedContours
public import Gaussian.ShiftHelfferSignedArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The raised cutoff central trace estimates in the exact characteristic area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped ComplexConjugate NNReal

namespace LevyProbe

set_option maxHeartbeats 700000 in
/-- The same central set in the actual characteristic area and the
retained two-height variance uses the final raised height. -/
theorem exists_eventually_lsy_deformed_native_raised_areas_of_joint
    {δ ω₁ ωℓ κ σ A : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hReserve : 5*δ+σ < ω₁/10) (hA : 1 < A)
    {density : ℝ≥0} (hρ : 0 < density)
    (hJoint : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2DeletionKernel u t f s p.1 p.2)
          {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0})
    (hConj : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f : ℝ → ℝ), Measurable f → ∀ s : ℝ,
        ∀ z v : ℂ, z.im ≠ 0 → v.im ≠ 0 →
          deformedShiftT2DeletionKernel u t f s (conj z) (conj v) =
            conj (deformedShiftT2DeletionKernel u t f (-s) z v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let rInner := M^(ω₁+κ-1)/compression
      let t := N^(9*ω₁/5-1)
      let low := N^(4*δ-1)
      let ε := N^(5*δ-1)
      let h := 1/(32*A^2)
      0 < ε ∧ ε ≤ (time:ℝ) ∧ (time:ℝ) ≤ t ∧ t ≤ h ∧
      ∀ (u : UpperEntries n) (r P : ℝ), 0 < r → r ≤ 1 → 1 ≤ P →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ, |s| ≤ N^σ →
          let R := N^P
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
          let χ := scaledShiftCutoff R
          let a := -(r/4)
          let b := r/4
          let D := Icc a b ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
          let F₁ := deformedShiftT1SolvedResidual u t f s
          let F₂ := deformedShiftT2DeletionKernel u t f s
          ‖∫ p in D, helfferDbarTwice f χ p.1 p.2*F₁ ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ N^(-c) ∧
          ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftVarianceContourAreaPair f f χ D D F₂‖ ≤ N^(-c) := by
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hσ,hω₃]
  obtain ⟨_,_,_,_,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hκ hJump hGap hω₃ hσ hReserve hA hρ
  obtain ⟨_,_,_,_,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨c,hc,hContour⟩ := exists_eventually_lsy_deformed_native_raised_contours_of_joint
    hδ hω hκ hJump hGap hω₃ hσ hReserve hA hρ hJoint hConj
  refine ⟨c,hc,?_⟩
  filter_upwards [hData,hLoop,hContour] with n hData hLoop hContour
  intro N M compression time cutoff rInner t low ε h
  obtain ⟨hε,hεq,hqt,hth,hContour⟩ := hContour
  obtain ⟨_,_,hFloor,_,_,_,hData⟩ := hData
  obtain ⟨_,hLoop⟩ := hLoop
  refine ⟨hε,hεq,hqt,hth,?_⟩
  intro u r P hr hr₁ hP hReg htWidth hu s hs R f χ a b D F₁ F₂
  obtain ⟨hη,hWin,htLow,hReg',hf,hχ,_⟩ := hData u r P hr hr₁ hP hReg htWidth hu
  obtain ⟨ht,_,_,_,hLoop⟩ := hLoop u 0 r low t hr hr₁ hη hWin hReg' htLow htWidth hu
  let S : Set ℂ := {z | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  let γ : ℝ := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  have hγ : 0 < γ := by unfold γ; positivity
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  have hRect (p : ℝ × ℝ) (hp : p ∈ D) : (p.1:ℂ)+(p.2:ℂ)*Complex.I ∈ S := by
    let z := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    have him : z.im = p.2 := by simp [z,Complex.mul_im]
    have hre : z.re = p.1 := by simp [z,Complex.mul_re]
    have hLoc : z.re ∈ Icc (0-r/4) (0+r/4) := by rw [hre,zero_sub,zero_add]; exact hp.1
    have hLow : 2*N^(4*δ-1) ≤ |z.im| := by rw [him]; exact le_trans hFloor hp.2.1
    have hh : h = 1/(16*A^2)/2 := by unfold h; ring
    have hHi : |z.im| ≤ 1/(16*A^2)/2 := by rw [him,← hh]; exact hp.2.2
    obtain ⟨hz,_,_,_,_,_,_,_,_,_,_,hStable,_⟩ := hLoop z hLoc hLow hHi
    exact ⟨abs_pos.mp hz,norm_pos_iff.mp ((half_pos hγ).trans_le hStable)⟩
  have hF₁ : DifferentiableOn ℂ F₁ S := differentiableOn_deformedShift_T1_solvedResidual u hu ht.le
    hf.continuous.measurable s
  have hF₂ : DifferentiableOn ℂ (uncurry F₂) (S ×ˢ {v : ℂ | v.im ≠ 0}) :=
    (hJoint n u t ht.le hu f hf.continuous.measurable s).mono (fun _ hw => ⟨hw.1.1,hw.2,hw.1.2⟩)
  have hab : a ≤ b := by unfold a b; linarith only [hr]
  have hεh := hεq.trans (hqt.trans hth)
  obtain ⟨_,hOne,hTwo⟩ := hContour u r P hr hr₁ hP hReg htWidth hu s hs
  rw [helfferDbarTwiceTwoSignIntegral_eq_area hf hχ hab hε hεh hF₁.continuousOn hRect] at hOne
  rw [helfferDbarTwiceTwoSignIntegral_nested_eq_areaPair hf hf hχ hab hε hεh hS hF₂ hRect] at hTwo
  exact ⟨hOne,hTwo⟩

end LevyProbe
