module

public import Gaussian.GOESpectralPhase
public import Gaussian.GOELoopDiscrepancy
public import Gaussian.GOELoopWeightedStieltjes

/-! The BEYY covariance bound for the actual exponential spectral test. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff Matrix

namespace LevyProbe

/-- The unnormalized trace covariance in Helffer–Sjöstrand is the matrix size
times the normalized loop covariance. -/
theorem shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance
    {n : ℕ} (hn : 0 < n) (μ : Measure (UpperEntries n))
    (W : UpperEntries n → ℂ) (E η : ℝ) :
    shiftResolventCovariance μ W E η = (n : ℂ) *
      complexBilinearCovariance μ W (fun w => traceResolvent w E η) := by
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hTr (w : UpperEntries n) : Matrix.trace (resolventMatrix w E η) =
      (n : ℂ) * traceResolvent w E η := by
    change (∑ i, diagonalResolvent w i E η) =
      (n : ℂ) * ((∑ i, diagonalResolvent w i E η) / (n : ℂ))
    field_simp [hN]
  have hMul (w : UpperEntries n) : W w * ((n : ℂ) * traceResolvent w E η) =
      (n : ℂ) * (W w * traceResolvent w E η) := by ring
  unfold shiftResolventCovariance complexBilinearCovariance
  simp_rw [hTr, hMul, integral_const_mul]
  ring

/-- The actual centered GOE characteristic weight satisfies the BEYY
covariance approximation. The three untilted spectral errors enter as
separate hypotheses. -/
theorem norm_shiftResolventCovariance_spectralPhase_sub_main_le
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C₁ C₂ : ℝ} (h₁ : ∀ x, |deriv f x| ≤ C₁) (h₂ : ∀ x, |deriv (deriv f) x| ≤ C₂)
    (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ)
    {m₀ : ℂ} (hRoot : 1 + ((E : ℂ) + (η : ℂ) * Complex.I) * m₀ + m₀^2 = 0)
    (hb : ((E : ℂ) + (η : ℂ) * Complex.I) + 2 * m₀ ≠ 0)
    {v₀ q₀ : ℂ} {A B C : ℝ}
    (hA : (∫ w, ‖traceResolvent w E η - m₀‖^2 ∂goe n) ≤ A)
    (hB : (∫ w, ‖normalizedResolventSquareTrace w E η - v₀‖ ∂goe n) ≤ B)
    (hC : (∫ w, ‖weightedEmpiricalStieltjes (fun x => Complex.ofReal (deriv f x)) w E η -
      q₀‖ ∂goe n) ≤ C) :
    let b := ((E : ℂ) + (η : ℂ) * Complex.I) + 2 * m₀
    let W := shiftSpectralPhase (goe n) f s
    let ψ := charFun ((goe n).map (centeredShiftSpectralStatistic (goe n) f)) s
    ‖shiftResolventCovariance (goe n) W E η - ((2 * Complex.I * (s : ℂ)) / b) * ψ * q₀‖ ≤
      (n : ℝ) * (‖b‖⁻¹ * (2 * A + (2 / (n : ℝ)) * B + (2 * |s| / (n : ℝ)) * C)) := by
  intro b W ψ
  let μ := goe n
  let D := shiftSpectralPhaseSiteDerivative μ f s
  let g (x : ℝ) := Complex.ofReal (deriv f x)
  let Q (w : UpperEntries n) := weightedEmpiricalStieltjes g w E η
  let r := (2 * Complex.I * (s : ℂ)) / (n : ℂ)
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hD (k : UpperIndex n) : Measurable (D k) :=
    measurable_shiftSpectralPhaseSiteDerivative μ hf h₂ s k
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hD' (k : UpperIndex n) (w : UpperEntries n) : ‖D k w‖ ≤ |s| * (2 * C₁) :=
    norm_shiftSpectralPhaseSiteDerivative_le μ h₁ s k w
  have hDiff (k : UpperIndex n) (w : UpperEntries n) (t : ℝ) :
      HasDerivAt (fun u => W (Function.update w k u)) (D k (Function.update w k t)) t :=
    hasDerivAt_shiftSpectralPhase_update μ hf h₂ s w k t
  have hResp (w : UpperEntries n) : goeResolventLoopResponse D w E η =
      (2 * Complex.I * (s : ℂ) * (n : ℂ)) * (W w * Q w) :=
    goeResolventLoopResponse_eq_weightedEmpiricalStieltjes hn D W g s w E η
      (shiftSpectralPhaseSiteDerivative_eq_spectral μ f s w)
  have hf' : Continuous (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.continuous
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp hf'.measurable
  have hgb (x : ℝ) : ‖g x‖ ≤ C₁ := by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs] using h₁ x
  have hQI : Integrable Q μ := integrable_weightedEmpiricalStieltjes_goe hn hg hgb E hη.ne'
  have hBound := norm_goe_resolvent_covariance_sub_spectral_main_le hn E hη s hRoot hb hW hD
    hWb hD' hDiff hResp hQI hA hB hC
  change ‖complexBilinearCovariance μ W (fun w => traceResolvent w E η) -
    (r / b) * (∫ w, W w ∂μ) * q₀‖ ≤ _ at hBound
  have hψ : (∫ w, W w ∂μ) = ψ := integral_shiftSpectralPhase_eq_charFun μ hf.continuous.measurable s
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hEq : shiftResolventCovariance μ W E η - ((2 * Complex.I * (s : ℂ)) / b) * ψ * q₀ =
      (n : ℂ) * (complexBilinearCovariance μ W (fun w => traceResolvent w E η) -
        (r / b) * (∫ w, W w ∂μ) * q₀) := by
    rw [shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance hn, hψ]
    dsimp only [r]
    field_simp [hN, show b ≠ 0 from hb]
  rw [hEq, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg n)

end LevyProbe
