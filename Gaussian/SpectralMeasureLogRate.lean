module

public import Gaussian.SpectralMeasureLogNormPole
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A polynomial first Poisson scale gives the logarithmic mixed transform bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The dyadic count is logarithmic in the matrix size when the first
height is polynomially bounded below. -/
theorem exists_dyadic_height_count_of_rpow_le {N r A : ℝ}
    (hN : 1 ≤ N) (hA : 0 ≤ A) (hr : N^(-A) ≤ r) :
    ∃ m : ℕ, 1 ≤ (2 : ℝ)^m*r ∧ (m : ℝ) ≤ (A/Real.log 2)*Real.log N+1 := by
  let q := (A*Real.log N)/Real.log 2
  let m := ⌈q⌉₊
  have hN₀ := zero_lt_one.trans_le hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hA (Real.log_nonneg hN)) hlog.le
  have hHeight : N^A ≤ (2:ℝ)^m := by
    rw [← Real.rpow_natCast]
    calc
      N^A = (2 : ℝ)^q := by
        rw [Real.rpow_def_of_pos hN₀,Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
        congr 1
        unfold q
        field_simp [hlog.ne']
      _ ≤ (2 : ℝ)^(m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hProd : N^A * N^(-A) = 1 := by rw [← Real.rpow_add hN₀,add_neg_cancel,Real.rpow_zero]
  refine ⟨m,?_,?_⟩
  · rw [← hProd]
    exact mul_le_mul hHeight hr (Real.rpow_nonneg hN₀.le _) (by positivity)
  · refine (Nat.ceil_lt_add_one hq).le.trans_eq ?_
    unfold q
    ring

/-- With the source-scale squared-resolvent control, the physical
transform on the mixed bulk has a uniform logarithmic bound down to the
real boundary. The same estimate bounds its real center velocity. -/
theorem norm_spectralMeasureStieltjes_le_log_of_pole_scale
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} (hw : 0 < w.im) {N r A U P : ℝ}
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hU : 0 ≤ U) (hP : 0 ≤ P) (hr : N^(-A) ≤ r)
    (hAnchor : ∀ η ≥ r, (spectralMeasureStieltjes μ ⟨w.re,η⟩).im ≤ U)
    (hPole : ∀ η ∈ Ioc 0 r,
      ‖∫ x, (spectralCauchyKernel (⟨w.re,η⟩ : ℂ) x)^2 ∂μ‖ ≤ P/r) :
    ‖spectralMeasureStieltjes μ w‖ ≤ ((P+1+7*U+5*A*U)/Real.log 2)*Real.log N := by
  have hN₁ : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 2).trans hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrPos : 0 < r := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN₁) _).trans_le hr
  obtain ⟨m,hm,hCount⟩ := exists_dyadic_height_count_of_rpow_le hN₁ hA hr
  have hBound := norm_spectralMeasureStieltjes_le_dyadic_of_pole_height μ hw hrPos
    (div_nonneg hP hrPos.le) m hm hAnchor hPole
  rw [div_mul_cancel₀ P hrPos.ne'] at hBound
  have hRatio : 1 ≤ Real.log N/Real.log 2 := (le_div_iff₀ hlog).mpr
    (by simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN)
  calc
    _ ≤ P+2*U+(1+5*(m : ℝ)*U) := hBound
    _ ≤ P+2*U+(1+5*((A/Real.log 2)*Real.log N+1)*U) := by gcongr
    _ = (P+1+7*U)+(5*A*U)*(Real.log N/Real.log 2) := by ring
    _ ≤ (P+1+7*U)*(Real.log N/Real.log 2)+(5*A*U)*(Real.log N/Real.log 2) :=
      add_le_add (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ P+1+7*U)) le_rfl
    _ = _ := by ring

end LevyProbe
