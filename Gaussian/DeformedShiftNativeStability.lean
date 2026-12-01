module

public import Gaussian.DeformedShiftSubordinatePole
public import Gaussian.WeakDiagonalCorridor

/-! The physical variance-kernel poles inherit the native bulk stability constants. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators ComplexConjugate Topology

namespace LevyProbe

private theorem poleSquareMean_eq_diagonal {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0) {w : ℂ} (hw : 0 < w.im) :
    (n : ℂ)⁻¹*∑ j, (inversePole (eigenvalue u) w j)^2 =
      (n : ℂ)⁻¹*∑ j, (inversePole (fun j => symmetricFill u j j) w j)^2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := fun j => symmetricFill u j j
  have h := hasDerivAt_finiteStieltjes (eigenvalue u) hw
  have h' := hasDerivAt_finiteStieltjes d hw
  have he : stieltjesVector (eigenvalue u) =ᶠ[𝓝 w] stieltjesVector d := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw)] with q hq
    have hA := traceResolvent_eq_stieltjesVector u q.re q.im
    rw [Complex.re_add_im] at hA
    have hB := traceResolvent_eq_diagonalStieltjesVector u hu hq
    exact hA.symm.trans hB
  have hDeriv := (h.congr_of_eventuallyEq he.symm).unique h'
  simpa only [Fintype.card_fin,d] using hDeriv

private theorem deformedShiftSubordinatePole_conj {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (j : Fin n) :
    deformedShiftSubordinatePole u t (conj z) j = conj (deformedShiftSubordinatePole u t z j) := by
  simp only [deformedShiftSubordinatePole,deformedShiftSubordinatePoint_conj u t hz,inversePole,
    map_inv₀,map_sub,Complex.conj_ofReal]

/-- Under the original finite-diagonal regularity, the stability factor is
bounded away from zero and each pole has the stated characteristic-height
bound. The same constants apply on the reflected native rectangle. -/
theorem eventually_deformedShift_native_stability {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      0 < t ∧ ∀ z : ℂ, z.re ∈ Icc (E₀-r/2) (E₀+r/2) → 0 < |z.im| → |z.im| ≤ H →
        b ≤ ‖1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖ ∧
        ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ b⁻¹ ∧
        ∀ j : Fin n, ‖deformedShiftSubordinatePole u t z j‖ ≤ (|z.im|+t/A)⁻¹ := by
  intro H b
  obtain ⟨n₀,hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨n₀,?_⟩
  intro n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  obtain ⟨ht,_,hCorr⟩ := hCorr n hn hn₀ u E₀ r η₀ t hr hr₁ hη₀ hScale hReg ht₁ ht₂ hu
  refine ⟨ht,?_⟩
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := by dsimp only [b]; exact lt_min zero_lt_one (by positivity)
  have hUpper (z : ℂ) (hE : z.re ∈ Icc (E₀-r/2) (E₀+r/2)) (hz : 0 < z.im) (hH : z.im ≤ H) :
      b ≤ ‖1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖ ∧
      ∀ j : Fin n, ‖deformedShiftSubordinatePole u t z j‖ ≤ (z.im+t/A)⁻¹ := by
    let w := deformedShiftSubordinatePoint u t z
    let m := freeStieltjes u t z.re z.im
    let d := fun j => symmetricFill u j j
    have hw : w = subordinatePoint u t z.re z.im := by
      simp only [w,subordinatePoint,deformedShiftSubordinatePoint,deformedFreeStieltjesComplex_of_im_nonneg u t hz.le,
        Complex.re_add_im]
    have hGeom := hCorr z.re z.im ⟨hE,hz,by linarith only [hz],hH⟩
    have hSlope : b ≤ (characteristicSlope d t w).re := by simpa only [← hw] using hGeom.2.2.2
    have hWi : w.im = z.im+t*m.im := by rw [hw,subordinatePoint_im]
    have hWBound : z.im+t/A ≤ w.im := by
      rw [hWi,div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hGeom.1) ht.le)
    have hLo : 0 < z.im+t/A := add_pos hz (div_pos ht hA₀)
    have hs (j : Fin n) : z.im+t/A ≤ ‖(eigenvalue u j : ℂ)-w‖ := by
      have h := Complex.abs_im_le_norm ((eigenvalue u j : ℂ)-w)
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_nonneg (hLo.trans_le hWBound).le] at h
      exact hWBound.trans h
    have hSlopeEq : characteristicSlope d t w = 1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z := by
      unfold characteristicSlope deformedShiftSubordinatePoleSquareMean
      rw [Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast]
      change _ = 1-(t : ℂ)*((n : ℂ)⁻¹*∑ j, (inversePole (eigenvalue u) w j)^2)
      rw [poleSquareMean_eq_diagonal hn₀ u hu (hLo.trans_le hWBound)]
      ring
    refine ⟨?_,fun j => ?_⟩
    · rw [← hSlopeEq]
      exact hSlope.trans (Complex.re_le_norm _)
    · change ‖((eigenvalue u j : ℂ)-w)⁻¹‖ ≤ _
      rw [norm_inv]
      exact (inv_le_inv₀ (hLo.trans_le (hs j)) hLo).2 (hs j)
  intro z hE hz hH
  have hNe := abs_pos.mp hz
  have hR : b ≤ ‖1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖ ∧
      ∀ j : Fin n, ‖deformedShiftSubordinatePole u t z j‖ ≤ (|z.im|+t/A)⁻¹ := by
    rcases lt_or_gt_of_ne hNe with h | h
    · have hzC : 0 < (conj z).im := by simpa only [Complex.conj_im,neg_pos] using h
      obtain ⟨hS,hP⟩ := hUpper (conj z) (by simpa only [Complex.conj_re] using hE) hzC
        (by simpa only [Complex.conj_im,abs_of_neg h] using hH)
      have hEq : deformedShiftSubordinatePoleSquareMean u t (conj z) =
          conj (deformedShiftSubordinatePoleSquareMean u t z) := by
        simp only [deformedShiftSubordinatePoleSquareMean,deformedShiftSubordinatePole_conj u t hNe,
          map_mul,map_inv₀,map_natCast,map_sum,map_pow]
      rw [hEq, ← Complex.conj_ofReal t, ← map_mul, ← map_one conj, ← map_sub,Complex.norm_conj] at hS
      refine ⟨hS,?_⟩
      intro j
      simpa only [deformedShiftSubordinatePole_conj u t hNe,Complex.norm_conj,Complex.conj_im,abs_of_neg h] using hP j
    · simpa only [abs_of_pos h] using hUpper z hE h (by simpa only [abs_of_pos h] using hH)
  refine ⟨hR.1,?_,hR.2⟩
  have hProd := deformedShiftSubordination_stability_mul_response hn₀ u ht hNe
  have hInv : 1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z =
      (1-(t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hProd)
  rw [hInv,norm_inv]
  exact (inv_le_inv₀ (hb.trans_le hR.1) hb).2 hR.1

end LevyProbe
