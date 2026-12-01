module

public import Gaussian.DeformedShiftActualHorizontalExterior

/-! The actual full phase covariance on the derivative of the altitude cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

namespace LevyProbe

/-- The flat scaled cutoff kills the real-axis discrepancy between the
complex covariance and its coordinate representation. -/
theorem shiftHelfferVertical_complex_eq_real
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Measurable W) {K : ℝ} (hK : 0 ≤ K)
    (hWB : ∀ w, ‖W w‖ ≤ K) {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    (fun p : ℝ×ℝ => helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2 *
        shiftComplexResolventCovariance μ W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) =
    (fun p : ℝ×ℝ => helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2 *
        shiftResolventCovariance μ W p.1 p.2) := by
  funext p
  rcases p with ⟨x,y⟩
  by_cases hy : y = 0
  · subst y
    have hz : deriv (scaledShiftCutoff R) 0 = 0 := by
      rw [(eventuallyEq_one_scaledShiftCutoff hR (show |(0:ℝ)| < R by rwa [abs_zero])).deriv_eq,deriv_const]
    simp [helfferDbarTwiceVertical,hz]
  · rw [shiftComplexResolventCovariance_eq_height hW hK hWB x hy]

/-- The two vertical cutoff terms in the full covariance integral have
a positive power at the original growing radius. Both height signs
use the same inverse-square bound, uniformly in the phase frequency. -/
theorem exists_deformedShift_actualVerticalCutoffPower
    {A B : ℝ} (hA : 1 < A) (hB : 1 < B) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ {n : ℕ}, 0 < n →
      let N := (n:ℝ)
      let R := N^(A+B+3)
      ∀ {q cutoff : ℝ≥0} {r : ℝ}, 0 < q → q ≤ 1 → q ≤ cutoff → (q:ℝ) ≤ r → 1 ≤ (ρ:ℝ)*R →
      ∀ (u : UpperEntries n) {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ s : ℝ,
      let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
      let μ := gaussianFrom u t
      let W := shiftSpectralPhase μ f s
      let F (xy : ℝ×ℝ) := helfferDbarTwiceVertical f (scaledShiftCutoff R) xy.1 xy.2 *
        shiftResolventCovariance μ W xy.1 xy.2
      Integrable F ∧ ‖∫ xy, F xy‖ ≤ C*N^(-c) := by
  obtain ⟨K₀,hK₀,hBound⟩ := exists_norm_integral_helfferDbarTwiceVertical_scaledCutoff_inv_sq_le
  obtain ⟨L,hL,hProfile⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨K₀*L*(2*Real.sqrt 2),by positivity,A+B-2,by linarith only [hA,hB],?_⟩
  intro n hn N R q cutoff r hq hq₁ hqc hqr hRad u t ht ht₁ s f μ W F
  let K := shiftComplexResolventCovariance μ W
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  obtain ⟨hf,hSupport,_,_,hMass,hDerivative,_,_,_,_⟩ := hProfile q cutoff r R hq hq₁ hqc hqr hR hRad
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfInt : Integrable f := hf.continuous.integrable_of_hasCompactSupport hSupport
  have hDfInt : Integrable (deriv f) :=
    hf₁.continuous_deriv_one.integrable_of_hasCompactSupport hSupport.deriv
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability _ _
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hK : Measurable K := measurable_shiftComplexResolventCovariance μ hW
  have hHeight (x y : ℝ) (hy : R ≤ |y|) :
      ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ (2*Real.sqrt 2*N^5)/|y|^2 := by
    have hy' : y ≠ 0 := abs_pos.mp (hR.trans_le hy)
    have hz : ((x:ℂ)+(y:ℂ)*Complex.I).im ≠ 0 := by simpa [Complex.mul_im] using hy'
    simpa only [K,μ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,mul_zero,zero_mul,mul_one,add_zero,zero_add] using
      norm_deformedShift_fullCovariance_spectralPhase_le_inv_height_sq hn u ht ht₁ hf.continuous.measurable s hz
  have hEq : (fun p : ℝ×ℝ => helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2*
      K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) = F :=
    shiftHelfferVertical_complex_eq_real hW zero_le_one hWb hR f
  obtain ⟨hF,h⟩ := hBound hR hL.le (show 0 ≤ 2*Real.sqrt 2*N^5 by positivity)
    hf₁ hfInt hDfInt hMass hDerivative K hK hHeight
  change Integrable (fun p : ℝ×ℝ => helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2*
    K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) at hF
  change ‖∫ p : ℝ×ℝ, helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2*
    K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ _ at h
  rw [hEq] at hF h
  refine ⟨hF,h.trans_eq ?_⟩
  have hPow : N^5/R = N^(-(A+B-2)) := by
    dsimp only [R]
    rw [← Real.rpow_natCast N 5,← Real.rpow_sub hN]
    congr 1
    norm_num
    ring
  rw [← hPow]
  ring

end LevyProbe
