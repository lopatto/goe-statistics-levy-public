module

public import Gaussian.WeakDiagonalPoint
public import Gaussian.WeakDiagonalScale

/-! The finite stochastic continuation implication on the Schur good event. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The exact Gaussian Schur threshold at a matrix and spectral parameter. -/
def deformedDiagonalSchurThreshold {n : ℕ} (y : UpperEntries n) (s : ℝ)
    (i : Fin n) (E η L : ℝ) : ℝ :=
  (2*L)*(Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2) +
    200000*L^2*s*Real.sqrt ((normalizedMinorResolventTrace y i E η).im/((n : ℝ)*η)) +
    2*s/((n : ℝ)*η)

/-- The Schur good event, a fixed trace neighborhood, and stable characteristic
bounds give quantitative diagonal and trace estimates in the actual model. -/
theorem deformedDiagonal_step_of_schur_good {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η c A b L : ℝ} (hs : 0 < s) (hη : 0 < η) (hc : 0 < c) (hb : 0 < b)
    (hL : 1 ≤ L) (hNη : 1 ≤ (n : ℝ)*η) :
    let d := fun i => symmetricFill u i i
    let m₀ := freeStieltjes u s E η
    let w₀ := subordinatePoint u s E η
    let m := traceResolvent y E η
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    let ξ := C*L^2/Real.sqrt ((n : ℝ)*η)
    c ≤ m₀.im → m₀.im ≤ A → characteristicMass d s w₀ ≤ 1 →
    b ≤ (characteristicSlope d s w₀).re → ‖m-m₀‖ ≤ ρ → ξ ≤ 1/4 →
    (∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ deformedDiagonalSchurThreshold y s i E η L) →
    ‖m-m₀‖ ≤ (8*A/b)*ξ ∧
    ∀ i, ‖diagonalResolvent y i E η-inversePole d w₀ i‖ ≤
      (2*(8*A/(b*c)+1))*ξ*(inversePole d w₀ i).im := by
  intro d m₀ w₀ m ρ C ξ hLow hUp hMass hSlope hNear hSmall hGood
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 < A := hc.trans_le (hLow.trans hUp)
  have hv : η+c*s ≤ w₀.im := by
    change η+c*s ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    have h := mul_le_mul_of_nonneg_left hLow hs.le
    nlinarith only [h]
  have hv₀ : 0 < w₀.im := (add_pos_of_pos_of_nonneg hη (mul_nonneg hc.le hs.le)).trans_le hv
  have hIm : m.im ≤ A+ρ := by
    have h := Complex.im_le_norm (m-m₀)
    rw [Complex.sub_im] at h
    linarith only [h,hNear,hUp]
  have hMinor (i : Fin n) : (normalizedMinorResolventTrace y i E η).im ≤ A+ρ+2 := by
    let m₁ := normalizedMinorResolventTrace y i E η
    have h := norm_traceResolvent_sub_active_le hn y {i} E η hη
    rw [← normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne'] at h
    simp only [Finset.card_singleton,Nat.cast_one,mul_one] at h
    have hDiff : ‖m₁-m‖ ≤ 2 := by
      rw [norm_sub_rev]
      exact h.trans (by exact (div_le_iff₀ (mul_pos hN hη)).2 (by linarith only [hNη]))
    have hImDiff := (Complex.im_le_norm (m₁-m)).trans hDiff
    rw [Complex.sub_im] at hImDiff
    change m₁.im ≤ A+ρ+2
    linarith only [hIm,hImDiff]
  let B := ξ*w₀.im
  have hB : 0 ≤ B := by
    have hC : 0 ≤ C := by unfold C; positivity
    have hξ : 0 ≤ ξ := by unfold ξ; positivity
    exact mul_nonneg hξ hv₀.le
  have hBsmall : B ≤ w₀.im/4 := by
    exact (mul_le_mul_of_nonneg_right hSmall hv₀.le).trans_eq (by ring)
  have hErr (i : Fin n) : ‖deformedDiagonalSchurError u y s i E η‖ ≤ B := by
    refine (hGood i).trans ?_
    have h := deformedDiagonalSchurThreshold_le hN hη hs.le hc hL hNη hv (hMinor i)
    exact h.trans_eq (by unfold B ξ; ring)
  have h := deformedDiagonal_step_of_near hn u y hDiag hs hη hc hb hB hLow hUp hMass hSlope
    hNear hBsmall hErr
  have hEq : B/w₀.im = ξ := by unfold B; exact mul_div_cancel_right₀ _ hv₀.ne'
  change ‖m-m₀‖ ≤ (8*A/b)*(B/w₀.im) ∧
    ∀ i, ‖diagonalResolvent y i E η-inversePole d w₀ i‖ ≤
      (2*(8*A/(b*c)+1))*(B/w₀.im)*(inversePole d w₀ i).im at h
  simpa only [hEq] using h

end LevyProbe
