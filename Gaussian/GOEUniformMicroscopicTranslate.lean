module

public import Gaussian.GOEOddFactorialTranslation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A bounded deterministic microscopic translation may vary with matrix size. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: the all-size GOE finite-kernel translation
bound tends to zero uniformly over each bounded interval of microscopic
translations. The translating sequence need not converge. -/
theorem eventually_norm_goe_factorialTest_translate_sub_lt {k : ℕ} (hk : 0 < k)
    {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d| ≤ M →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i+d))-
        factorialTest (goe n) 0 (semicircleDensity 0) F‖ < ε := by
  obtain ⟨R₀,hSupport⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp hFc.isBounded
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hSupport' (v : Fin k → ℝ) (hv : v ∈ tsupport F) (i : Fin k) : |v i| ≤ R := by
    have hvn : ‖v‖ ≤ R₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hSupport hv
    exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i : |v i| ≤ ‖v‖).trans
      (hvn.trans (le_max_left _ _))
  obtain ⟨C,hC,hCompare⟩ := exists_norm_goe_factorialTest_translate_sub_le_continuous hk
    (show 0 ≤ 2*R by positivity)
  have hStrip := eventually_goeHermiteMicroscopicScale_small (add_nonneg hR hM)
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp hCast
  have hInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hSqrt
  have hDiv : Tendsto (fun n : ℕ => M/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hCast).const_mul M
  have hRate : Tendsto (fun n : ℕ => Real.sqrt (C*((Real.sqrt (n : ℝ))⁻¹+M/(n : ℝ)))*
      ∫ v, ‖F v‖) atTop (𝓝 0) := by
    have h := (hInv.add hDiv).const_mul C
    simp only [add_zero,mul_zero] at h
    simpa only [Function.comp_apply,Real.sqrt_zero,zero_mul] using
      ((Real.continuous_sqrt.tendsto (0:ℝ)).comp h).mul_const (∫ v, ‖F v‖)
  filter_upwards [eventually_ge_atTop k,hStrip,hRate.eventually_lt_const hε] with n hn hStrip_n hRate_n
  have hnPos := hk.trans_le hn
  have hScale₀ := (goeHermiteMicroscopicScale_pos hnPos).le
  have hBound (a b : ℝ) (hab : a ≤ b) (hI : Icc a b ⊆ Icc (-M) M) (hLen : b-a ≤ M) :
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i-b))-
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i-a))‖ < ε := by
    have h := hCompare hn hab F hF hFc (fun v hv => ⟨fun i j =>
      (abs_sub _ _).trans (by linarith only [hSupport' v hv i,hSupport' v hv j]),fun i t ht => by
      rw [abs_mul,abs_of_nonneg hScale₀]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (hSupport' v hv i) (abs_le.mpr (hI ht)))) hScale₀).trans hStrip_n⟩)
    have hDom : Real.sqrt (C*((Real.sqrt (n : ℝ))⁻¹+(b-a)/(n : ℝ)))*(∫ v, ‖F v‖) ≤
        Real.sqrt (C*((Real.sqrt (n : ℝ))⁻¹+M/(n : ℝ)))*(∫ v, ‖F v‖) := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right hLen (Nat.cast_nonneg n))) hC))
      (integral_nonneg fun _ => norm_nonneg _ : 0 ≤ ∫ v, ‖F v‖)
    exact (h.trans hDom).trans_lt hRate_n
  intro d hd
  have hTwo := abs_le.mp hd
  by_cases hd₀ : 0 ≤ d
  · have h := hBound (-d) 0 (by linarith only [hd₀])
      (fun t ht => ⟨by linarith only [ht.1,hTwo.2],by linarith only [ht.2,hM]⟩)
      (by linarith only [hTwo.2])
    rw [norm_sub_rev] at h
    simpa only [sub_neg_eq_add,sub_zero] using h
  · have h := hBound 0 (-d) (by linarith only [lt_of_not_ge hd₀])
      (fun t ht => ⟨by linarith only [ht.1,hM],by linarith only [ht.2,hTwo.1]⟩)
      (by linarith only [hTwo.1])
    simpa only [sub_neg_eq_add,sub_zero] using h

end LevyProbe
