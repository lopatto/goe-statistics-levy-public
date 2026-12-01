module

public import Gaussian.GOELoopCentered

/-! BEYY v3's loop covariance bound with separately stated spectral discrepancies. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- After identifying the spectral derivative response, the exact centered
GOE loop has the three indicated discrepancy errors. Their estimates may
come from separate local and global inputs. -/
theorem norm_goe_resolvent_covariance_sub_spectral_main_le
    {n : ℕ} (hn : 0 < n) (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ)
    {m₀ : ℂ} (hRoot : 1 + ((E : ℂ) + (η : ℂ) * Complex.I) * m₀ + m₀^2 = 0)
    (hb : ((E : ℂ) + (η : ℂ) * Complex.I) + 2 * m₀ ≠ 0)
    {W Q : UpperEntries n → ℂ} {D : UpperIndex n → UpperEntries n → ℂ}
    (hW : Measurable W) (hD : ∀ k, Measurable (D k))
    (hWb : ∀ w, ‖W w‖ ≤ 1) {M' : ℝ} (hD' : ∀ k w, ‖D k w‖ ≤ M')
    (hDiff : ∀ k w t, HasDerivAt (fun u => W (Function.update w k u))
      (D k (Function.update w k t)) t)
    (hResponse : ∀ w, goeResolventLoopResponse D w E η =
      (2 * Complex.I * (s : ℂ) * (n : ℂ)) * (W w * Q w))
    (hQI : Integrable Q (goe n)) {v₀ q₀ : ℂ} {A B C : ℝ}
    (hA : (∫ w, ‖traceResolvent w E η - m₀‖^2 ∂goe n) ≤ A)
    (hB : (∫ w, ‖normalizedResolventSquareTrace w E η - v₀‖ ∂goe n) ≤ B)
    (hC : (∫ w, ‖Q w - q₀‖ ∂goe n) ≤ C) :
    let b := ((E : ℂ) + (η : ℂ) * Complex.I) + 2 * m₀
    let r := (2 * Complex.I * (s : ℂ)) / (n : ℂ)
    ‖complexBilinearCovariance (goe n) W (fun w => traceResolvent w E η) -
      (r / b) * (∫ w, W w ∂goe n) * q₀‖ ≤
      ‖b‖⁻¹ * (2 * A + (2 / (n : ℝ)) * B + (2 * |s| / (n : ℝ)) * C) := by
  intro b r
  let μ := goe n
  let m (w : UpperEntries n) := traceResolvent w E η
  let X (w : UpperEntries n) := m w - m₀
  let V (w : UpperEntries n) := normalizedResolventSquareTrace w E η
  let V' (w : UpperEntries n) := V w - v₀
  let Y (w : UpperEntries n) := Q w - q₀
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc2 : (n : ℂ)^2 ≠ 0 := pow_ne_zero 2 hc
  have hXI : Integrable (fun w => X w^2) μ := integrable_traceResolvent_sub_const_sq_goe hn E hη m₀
  have hVI : Integrable V μ := integrable_normalizedResolventSquareTrace_goe E hη
  have hV'I : Integrable V' μ := hVI.sub (integrable_const v₀)
  have hYI : Integrable Y μ := hQI.sub (integrable_const q₀)
  have hmM : Measurable m := by
    change Measurable (fun w : UpperEntries n => (∑ i, resolventEntry w i i E η) / (n : ℂ))
    exact (Finset.measurable_sum _ (fun i _ =>
      (continuous_resolventEntry i i E η hη.ne').measurable)).div_const _
  have hmI : Integrable m μ :=
    (integrable_const (η⁻¹)).mono' hmM.aestronglyMeasurable
      (ae_of_all _ fun w => norm_traceResolvent_le_inv_height hn w E η hη)
  have hXcenter : complexBilinearCovariance μ W X = complexBilinearCovariance μ W m :=
    complexBilinearCovariance_sub_const_right hmI hW hWb m₀
  have hVcenter : complexBilinearCovariance μ W V' = complexBilinearCovariance μ W V :=
    complexBilinearCovariance_sub_const_right hVI hW hWb v₀
  have hResponse' (w : UpperEntries n) : goeResolventLoopResponse D w E η =
      (n : ℂ)^2 * (r * (W w * (q₀ + Y w))) := by
    rw [hResponse]
    dsimp only [Y, r]
    field_simp [hc]
    ring
  have hR : ((n : ℂ)^2)⁻¹ * (∫ w, goeResolventLoopResponse D w E η ∂μ) =
      r * (∫ w, W w * (q₀ + Y w) ∂μ) := by
    simp_rw [hResponse', integral_const_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc2, one_mul]
  have hLoop := goe_resolvent_loop_covariance hn E hη hRoot hW hD hWb hD' hDiff
  change b * complexBilinearCovariance μ W m =
    -complexBilinearCovariance μ W (fun w => X w^2) -
    (n : ℂ)⁻¹ * complexBilinearCovariance μ W V +
    ((n : ℂ)^2)⁻¹ * ∫ w, goeResolventLoopResponse D w E η ∂μ at hLoop
  rw [← hXcenter, ← hVcenter, hR] at hLoop
  have hBound := norm_complexBilinearCovariance_sub_loop_main_le hW hWb hXI hV'I hYI hb hLoop
  rw [hXcenter] at hBound
  have hNormN : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hNormr : ‖r‖ = 2 * |s| / (n : ℝ) := by
    unfold r
    simp [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  rw [hNormN, hNormr, ← div_eq_mul_inv] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _)))
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
      (mul_le_mul_of_nonneg_left hB (by positivity)))
    (mul_le_mul_of_nonneg_left hC (by positivity))

end LevyProbe
