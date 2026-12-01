module

public import Gaussian.LSYDeformedRaisedContourTestData
public import Gaussian.DeformedShiftT1CentralContour
public import Gaussian.DeformedShiftT2NativeContour
import Mathlib.Tactic.Linarith

/-! The exact common cutoff for the original native central stochastic loop. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ComplexConjugate NNReal

namespace LevyProbe

set_option maxHeartbeats 650000 in
/-- The native central T1 and T2 errors use the same growing primitive
and the final lower height N^(5δ−1). This height is above the local
law floor, so all joint Schur estimates remain valid on both signs. -/
theorem exists_eventually_lsy_deformed_native_raised_contours_of_joint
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
          let F₁ := deformedShiftT1SolvedResidual u t f s
          let H₂ (z : ℂ) := helfferDbarTwiceTwoSignIntegral f χ a b ε h (deformedShiftT2DeletionKernel u t f s z)
          ‖helfferDbarTwiceRectangleIntegral f χ a b ε h F₁‖ ≤ N^(-c) ∧
          ‖helfferDbarTwiceTwoSignIntegral f χ a b ε h F₁‖ ≤ N^(-c) ∧
          ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*helfferDbarTwiceTwoSignIntegral f χ a b ε h H₂‖ ≤ N^(-c) := by
  obtain ⟨B,hB,V,hV,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hκ hJump hGap hω₃ hσ hReserve hA hρ
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hσ,hω₃]
  have hδω : 4*δ < ω₁ := by linarith only [hReserve,hσ,hω,hδ]
  have hFreq : σ+δ < ω₁/2 := by linarith only [hReserve,hω,hδ]
  have hReserve₂ : 3*δ+σ < ω₁/10 := by linarith only [hReserve,hδ]
  obtain ⟨c₁,hc₁,h₁⟩ := exists_eventually_deformedShiftT1_central_contours_le_above_floor
    hδ hδ₄ hω hδω hFreq hA hB.le hV.le
  obtain ⟨c₂,hc₂,h₂⟩ := exists_eventually_deformedShiftT2_native_contours_le_above_floor_of_joint
    hδ hω hω₃ hσ hReserve₂ hA hB.le hJoint hConj
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c,hc,?_⟩
  filter_upwards [hData,h₁,h₂] with n hData h₁ h₂
  intro N M compression time cutoff rInner t low ε h
  obtain ⟨hN,hEll,hEllε,hεq,hqt,hth,hData⟩ := hData
  obtain ⟨_,_,h₁⟩ := h₁
  obtain ⟨_,_,_,_,h₂⟩ := h₂
  have hqh := hqt.trans hth
  refine ⟨hEll.trans_le hEllε,hεq,hqt,hth,?_⟩
  intro u r P hr hr₁ hP hReg htWidth hu s hs R f χ a b F₁ H₂
  obtain ⟨hη,hWin,htLo,hReg',hf,hχ,hEven,hSup,ha,hb,hFlat,hFlat',hL₁,hL₂,hPhase⟩ :=
    hData u r P hr hr₁ hP hReg htWidth hu
  have hOne := h₁ ε hEllε hεq u 0 r low t hr hr₁ hη hWin hReg' htLo htWidth hu f χ
    hf hχ hEven hSup hqh (by simpa only [zero_sub] using ha) (by simpa only [zero_add] using hb)
    hFlat hFlat' (by simpa only [zero_sub,zero_add] using hL₁) (by simpa only [zero_sub,zero_add] using hL₂)
    hPhase s hs
  have hTwo := h₂ ε hEllε hεq u 0 r low hr hr₁ hη hWin hReg' htLo htWidth hu f χ
    hf hχ hEven (by simpa only [zero_sub] using ha) (by simpa only [zero_add] using hb)
    hFlat hFlat' (by simpa only [zero_sub,zero_add] using hL₁) (by simpa only [zero_sub,zero_add] using hL₂) s hs
  have hc₁' : N^(-c₁) ≤ N^(-c) := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))
  have hc₂' : N^(-c₂) ≤ N^(-c) := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right _ _))
  refine ⟨?_,?_,?_⟩
  · simpa only [F₁,helfferDbarTwiceRectangleIntegral,zero_sub,zero_add] using hOne.1.trans hc₁'
  · simpa only [F₁,helfferDbarTwiceTwoSignIntegral,helfferDbarTwiceRectangleIntegral,zero_sub,zero_add]
      using hOne.2.trans hc₁'
  · simpa only [H₂,zero_sub,zero_add] using hTwo.trans hc₂'

end LevyProbe
