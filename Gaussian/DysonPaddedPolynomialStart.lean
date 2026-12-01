module

public import Gaussian.DysonPaddedTraceBudgets
public import Gaussian.AffineSpectralMeasure

/-! The physical ghost locations permit a uniform polynomial cap on the actual padded starts. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- After adding and compressing the ghosts, both full starting arrays
and their difference obey polynomial caps for the original choices. -/
theorem eventually_abs_dysonPaddedCenteredStart_le {A C Cenv : ℝ}
    (hA : 0 ≤ A) (hAC : A ≤ C) (hC : 5 ≤ C) (hEnv : 0 ≤ Cenv) :
    ∀ᶠ n : ℕ in atTop, ∀ (center : Bool → Fin (n+1)) (x : Bool → Fin (n+1) → ℝ),
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let outer := 2*N^(C+200)
      let gap := N^5
      let y (b : Bool) := dysonPaddedCenteredInput (center b)
        (dysonPaddedAdaptiveOuter outer (x b)) gap 0 (x b)
      (∀ i, |x true i| ≤ N^A+1) → (∀ i, |x false i| ≤ 2*Cenv) →
      (∀ b i, |y b i| ≤ 4*M^(C+200)) ∧ (∀ i, |y true i-y false i| ≤ 8*M^(C+200)) := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hCast.eventually_ge_atTop (2*Cenv)] with n hE
  intro center x N M outer gap y hX hY
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ n+1)
  have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hNM : N ≤ M := by dsimp [N,M]; push_cast; linarith
  let P := M^(C+200)
  have hP₁ : 1 ≤ P := Real.one_le_rpow hM (by linarith only [hC])
  have hMP : M ≤ P := calc
    M = M^(1:ℝ) := (Real.rpow_one M).symm
    _ ≤ P := Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hC])
  have hPow : N^A ≤ P :=
    (Real.rpow_le_rpow (by positivity) hNM hA).trans
      (Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hAC]))
  have hOut : outer ≤ 2*P := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) hNM (by linarith only [hC] : 0 ≤ C+200)) zero_le_two
  have hG : M*gap ≤ P := calc
    _ ≤ M*M^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNM _) (by positivity)
    _ = M^(6:ℕ) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM (by push_cast; linarith only [hC])
  have hx (b : Bool) (i : Fin (n+1)) : |x b i| ≤ 2*P := by
    cases b
    · have hY₀ := (hY i).trans (show 2*Cenv ≤ N from hE)
      linarith only [hY₀,hNM,hMP,hP₁]
    · linarith only [hX i,hPow,hP₁]
  have hQ (b : Bool) : ‖x b‖ ≤ 2*P :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs]
      exact hx b i
  have hNorm (b : Bool) (i : Fin (2*n+1)) : |y b i| ≤ 4*P := by
    let o := dysonPaddedAdaptiveOuter outer (x b)
    have ho : 0 ≤ o := (show 0 ≤ outer by positivity).trans (le_max_left _ _)
    have ho' : o ≤ 3*P := max_le
      (hOut.trans (by linarith only [hP₁])) (by linarith only [hQ b,hP₁])
    have hcap (i : Fin (n+1)) : |x b i| ≤ o := by
      have h := norm_le_pi_norm (x b) i
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    have hBound := abs_dysonPaddedStart_le_outer_add_gap (center b) ho (by positivity : 0 ≤ gap) hcap i
    change |dysonPaddedEnergyScale n*(dysonPaddedStart (center b) o gap (x b) i-0)| ≤ _
    rw [sub_zero,abs_mul,abs_of_pos (dysonPaddedEnergyScale_pos n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (dysonPaddedEnergyScale_bounds n).2).trans
      (hBound.trans (by linarith only [ho',hG]))
  refine ⟨hNorm,?_⟩
  intro i
  have h := abs_sub_le (y true i) (0:ℝ) (y false i)
  simp only [sub_zero,zero_sub,abs_neg] at h
  change |y true i-y false i| ≤ 8*P
  exact h.trans ((add_le_add (hNorm true i) (hNorm false i)).trans_eq (by ring))

end LevyProbe
