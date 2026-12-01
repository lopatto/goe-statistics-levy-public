module

public import Gaussian.SpectralMeasureLogRate
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Logarithmic drift bounds for the actual mixed real subordination roots. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The physical real root stays within the initial anchor corridor.
A logarithmic norm bound for those initial poles transfers directly to
the exact mixed center drift. -/
theorem norm_spectralMeasure_real_root_le_log_of_initial_poles
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t E E₀ R N r A U P : ℝ}
    (ht : 0 < t) {m : ℂ} (hm : 0 < m.im)
    (hFixed : spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m) = m)
    (hInside : |E-E₀|+Real.sqrt t ≤ R)
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hU : 0 ≤ U) (hP : 0 ≤ P) (hr : N^(-A) ≤ r)
    (hAnchor : ∀ e : ℝ, |e-E₀| ≤ R → ∀ η ≥ r,
      (spectralMeasureStieltjes μ ⟨e,η⟩).im ≤ U)
    (hPole : ∀ e : ℝ, |e-E₀| ≤ R → ∀ η ∈ Ioc 0 r,
      ‖∫ x, (spectralCauchyKernel (⟨e,η⟩ : ℂ) x)^2 ∂μ‖ ≤ P/r) :
    ‖m‖ ≤ ((P+1+7*U+5*A*U)/Real.log 2)*Real.log N := by
  let w := (E : ℂ)+(t : ℂ)*m
  have hw : 0 < w.im := by
    dsimp only [w]
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht hm
  have hShift : ‖(t : ℂ)*m‖ ≤ Real.sqrt t :=
    norm_subordination_shift_le_sqrt μ ht (by rw [Complex.ofReal_im]) hm hFixed
  have hDisp : |w.re-E| ≤ Real.sqrt t := by
    dsimp only [w]
    rw [Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans hShift
  have hArea : |w.re-E₀| ≤ R := (abs_sub_le w.re E E₀).trans
    ((add_le_add hDisp le_rfl).trans (by rwa [add_comm]))
  have he : spectralMeasureStieltjes μ w = m := hFixed
  rw [← he]
  exact norm_spectralMeasureStieltjes_le_log_of_pole_scale μ hw hN hA hU hP hr
    (hAnchor w.re hArea) (hPole w.re hArea)

/-- Integrating an exact positive-time rank velocity gives its linear
drift bound from a deterministic initial center, using only continuity
at time zero. -/
theorem abs_mixed_center_sub_initial_le_of_rate_bound {γ rate : ℝ → ℝ} {T K t : ℝ}
    (hγ : ContinuousOn γ (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hVelocity : ∀ a ∈ Ioo 0 T, HasDerivAt γ (-(rate a)) a)
    (hK : ∀ a ∈ Ioo 0 T, |rate a| ≤ K) :
    |γ t-γ 0| ≤ K*t := by
  have hDiff : DifferentiableOn ℝ γ (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun a ha => (hVelocity a ha).differentiableAt.differentiableWithinAt
  have hD (a : ℝ) (ha : a ∈ interior (Icc 0 T)) : |deriv γ a| ≤ K := by
    have h : a ∈ Ioo 0 T := by simpa only [interior_Icc] using ha
    rw [(hVelocity a h).deriv,abs_neg]
    exact hK a h
  have hZero : 0 ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hUpper := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hγ hDiff
    (fun a ha => (abs_le.mp (hD a ha)).2) 0 hZero t ht ht.1
  have hLower := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hγ hDiff
    (fun a ha => (abs_le.mp (hD a ha)).1) 0 hZero t ht ht.1
  rw [abs_le]
  exact ⟨by simpa only [sub_zero,neg_mul] using hLower,by simpa only [sub_zero] using hUpper⟩

end LevyProbe
