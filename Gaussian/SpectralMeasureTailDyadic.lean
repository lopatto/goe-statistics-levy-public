module

public import Gaussian.PoissonHeightComparisons
public import Gaussian.SpectralMeasurePoissonMass

/-! A logarithmic Cauchy-kernel tail bound from exact dyadic Poisson anchors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Once the dyadic anchors from radius r reach radius 1, each annulus
costs at most five times the corresponding imaginary Stieltjes value. -/
theorem norm_setIntegral_spectralCauchyKernel_compl_le_dyadic
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} (hw : 0 < w.im) {r U : ℝ}
    (hr : 0 < r) (m : ℕ) (hLast : 1 ≤ (2 : ℝ)^m*r)
    (hAnchor : ∀ j < m, (spectralMeasureStieltjes μ ⟨w.re,(2 : ℝ)^j*r⟩).im ≤ U) :
    ‖∫ x in (Icc (w.re-r) (w.re+r))ᶜ, spectralCauchyKernel w x ∂μ‖ ≤
      1+5*(m : ℝ)*U := by
  let I := (Icc (w.re-r) (w.re+r))ᶜ
  let R := fun j : ℕ => (2 : ℝ)^j*r
  let f := spectralCauchyKernel w
  let g := fun j x => (spectralCauchyKernel ⟨w.re,R j⟩ x).im
  let G := fun x => 1+5*∑ j ∈ Finset.range m, g j x
  have hR (j : ℕ) : 0 < R j := by unfold R; positivity
  have hPos (j : ℕ) (x : ℝ) : 0 ≤ g j x := by unfold g; rw [spectralCauchyKernel_im_mk]; positivity
  have hG (x : ℝ) : 0 ≤ G x := by
    unfold G
    exact add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => hPos j x))
  have hPole (x : ℝ) (hx : x ∈ I) : ‖f x‖ ≤ G x := by
    have hxR : r ≤ |x-w.re| := by
      by_contra! h
      rw [abs_lt] at h
      exact hx ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hAbs : 0 < |x-w.re| := hr.trans_le hxR
    have hNorm : ‖f x‖ ≤ |x-w.re|⁻¹ := by
      have h := Complex.abs_re_le_norm ((x : ℂ)-w)
      rw [Complex.sub_re,Complex.ofReal_re] at h
      unfold f spectralCauchyKernel
      rw [norm_inv]
      exact inv_anti₀ hAbs h
    by_cases hBig : 1 ≤ |x-w.re|
    · exact (hNorm.trans (inv_le_one_of_one_le₀ hBig)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hPos j x)))
    · have hShort : |x-w.re| < R m := (lt_of_not_ge hBig).trans_le hLast
      let hWitness : ∃ j, |x-w.re| < R j := ⟨m,hShort⟩
      let k := Nat.find hWitness
      have hk : k ≤ m := Nat.find_min' hWitness hShort
      have hk₀ : k ≠ 0 := by
        intro hZero
        have hQ := Nat.find_spec hWitness
        change |x-w.re| < R k at hQ
        rw [hZero] at hQ
        simp only [R,pow_zero,one_mul] at hQ
        exact (not_lt_of_ge hxR) hQ
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
      have hjm : j < m := Nat.lt_of_succ_le (hj ▸ hk)
      have hjK : j < Nat.find hWitness := by
        change j < k
        rw [hj]
        exact Nat.lt_succ_self j
      have hjR : R j ≤ |x-w.re| := le_of_not_gt (Nat.find_min hWitness hjK)
      have hjS : |x-w.re| ≤ 2*R j := by
        have hQ := Nat.find_spec hWitness
        change |x-w.re| < R k at hQ
        rw [hj] at hQ
        have he : R (j+1) = 2*R j := by unfold R; rw [pow_succ]; ring
        exact hQ.le.trans_eq he
      have hSq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*R j)).mpr hjS
      rw [sq_abs] at hSq
      have hAnn : (R j)⁻¹ ≤ 5*g j x := by
        unfold g
        rw [spectralCauchyKernel_im_mk,← mul_div_assoc,← one_div,
          div_le_div_iff₀ (hR j) (by positivity)]
        nlinarith only [hSq]
      exact ((hNorm.trans (inv_anti₀ (hR j) hjR)).trans hAnn).trans
        ((mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun k => g k x) (fun k _ => hPos k x) (Finset.mem_range.mpr hjm)) (by norm_num)).trans
            (le_add_of_nonneg_left zero_le_one))
  have hg (j : ℕ) : Integrable (g j) μ := Complex.imCLM.integrable_comp
    (integrable_spectralCauchyKernel μ (z := ⟨w.re,R j⟩) (hR j))
  have hInt : Integrable G μ := (integrable_const 1).add
    ((integrable_finsetSum _ (fun j _ => hg j)).const_mul 5)
  have hI : MeasurableSet I := measurableSet_Icc.compl
  have hf := integrable_spectralCauchyKernel μ hw
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hf.norm.integrableOn
    hInt.integrableOn hI hPole).trans ((setIntegral_le_integral hInt (ae_of_all _ hG)).trans ?_))
  change (∫ x, (1 : ℝ)+5*∑ j ∈ Finset.range m, g j x ∂μ) ≤ _
  rw [integral_add (integrable_const 1) ((integrable_finsetSum _ (fun j _ => hg j)).const_mul 5),integral_const_mul,
    integral_finsetSum _ (fun j _ => hg j)]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  apply add_le_add (le_refl (1 : ℝ))
  rw [mul_assoc (5 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5)
  calc
    (∑ j ∈ Finset.range m, ∫ x, g j x ∂μ) ≤ ∑ _j ∈ Finset.range m, U := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show (∫ x, g j x ∂μ) = (spectralMeasureStieltjes μ ⟨w.re,R j⟩).im from
        integral_im (integrable_spectralCauchyKernel μ (z := ⟨w.re,R j⟩) (hR j))]
      exact hAnchor j (Finset.mem_range.mp hj)
    _ = (m : ℝ)*U := by simp

end LevyProbe
