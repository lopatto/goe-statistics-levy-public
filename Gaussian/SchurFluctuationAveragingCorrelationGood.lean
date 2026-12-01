module

public import Gaussian.SchurFluctuationAveragingMinorControl
public import Gaussian.WeakOffDiagonal

/-! The Gaussian diagonal and linear Ward events control normalized
off-diagonal entries on every bounded retained principal block. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The relative weak diagonal law and the conditional Gaussian linear tests
give the normalized correlation bound on any retained pair after a bounded
number of deletions. -/
theorem norm_excludedSchurCoefficient_corr_le_of_gaussianLinearWardGood {n : ℕ}
    (u y : UpperEntries n) {s E η c L : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hc : 0 < c) (hL : 0 ≤ L) (z : ℂ) (hz : 0 < z.im) (hsz : c*s ≤ z.im)
    (m : ℕ) (i : Fin n) (S : Finset (Fin n)) (hS : (insert i S).card ≤ m) :
    let d := fun i => symmetricFill u i i
    let g := inversePole d z
    let ϕ := Real.sqrt (256*L^2/c/((n : ℝ)*η))
    8*(m : ℝ)*ϕ ≤ 1 → 8*(m : ℝ)*ϕ^2 ≤ 1/4 →
    (∀ a, ‖diagonalResolvent y a E η-g a‖ ≤ (g a).im/4) →
    2*(16*L^2*s/((n : ℝ)*η))/z.im ≤ 1/2 →
    y ∈ gaussianLinearWardGood s E η L →
    let A := excludedSchurCoefficient y i S E η
    ∀ j k : {a : Fin n // a ≠ i}, j ≠ k → j.val ∉ S → k.val ∉ S →
      ‖A j k‖ ≤ (4*ϕ)*Real.sqrt (‖A j j‖*‖A k k‖) := by
  intro d g ϕ hSmall₁ hSmall₂ hDiag hAbsorb hGood A
  let w (a : Fin n) := Real.sqrt ‖g a‖
  have hG (a : Fin n) : g a ≠ 0 := by
    change ((d a : ℂ)-z)⁻¹ ≠ 0
    apply inv_ne_zero
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at him
    exact hz.ne' him
  have hw (a : Fin n) : 0 < w a := Real.sqrt_pos.2 (norm_pos_iff.2 (hG a))
  have hW (a : Fin n) : (w a)^2 = ‖g a‖ := Real.sq_sqrt (norm_nonneg _)
  have hIm (a : Fin n) : 0 ≤ (g a).im := by
    change 0 ≤ (inversePole d z a).im
    rw [inversePole_im_eq_height_mul_normSq]
    exact mul_nonneg hz.le (Complex.normSq_nonneg _)
  have hLower (a : Fin n) : 3*(w a)^2/4 ≤ ‖resolventEntry y a a E η‖ := by
    have ht := norm_add_le (g a-diagonalResolvent y a E η) (diagonalResolvent y a E η)
    rw [sub_add_cancel,norm_sub_rev] at ht
    rw [hW]
    change 3*‖g a‖/4 ≤ ‖diagonalResolvent y a E η‖
    linarith only [ht,hDiag a,Complex.im_le_norm (g a)]
  have hFull (a : Fin n) : ‖diagonalResolvent y a E η-g a‖ ≤ (g a).im :=
    (hDiag a).trans (by linarith only [hIm a])
  have hOff (a b : Fin n) (hab : a ≠ b) :
      ‖resolventEntry y a b E η‖ ≤ ϕ*w a*w b := by
    let b' : {x : Fin n // x ≠ a} := ⟨b,hab.symm⟩
    have h :=
      sq_norm_resolventEntry_le_im_inversePole_mul_im_inversePole u y a b'
        hs hη hc hL z hz hsz hFull hAbsorb (hGood a b')
    change ‖resolventEntry y a b E η‖^2 ≤ _ at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (hw a).le) (hw b).le)).1
    rw [mul_pow,mul_pow,hW,hW,show ϕ^2 = 256*L^2/c/((n : ℝ)*η) by
      unfold ϕ
      exact Real.sq_sqrt (by positivity)]
    refine h.trans ?_
    have hC : 0 ≤ 256*L^2/c/((n : ℝ)*η) := by positivity
    have hMul := mul_le_mul (Complex.im_le_norm (g a)) (Complex.im_le_norm (g b)) (hIm b) (norm_nonneg _)
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hMul hC
  intro j k hjk hj hk
  exact norm_excludedSchurCoefficient_corr_le y w hw hη (Real.sqrt_nonneg _)
    hLower hOff m hSmall₁ hSmall₂ i S hS j k hj hk hjk

end LevyProbe
