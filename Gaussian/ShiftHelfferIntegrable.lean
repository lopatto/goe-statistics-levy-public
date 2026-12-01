module

public import Gaussian.ShiftHelfferScalar
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Integrability and explicit height bounds for the Helffer–Sjöstrand kernel. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The pole of the resolvent is bounded by the inverse absolute height. -/
theorem norm_helfferScalarResolvent_le_inv_height (a x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ‖helfferScalarResolvent a x y‖ ≤ |y|⁻¹ := by
  let z : ℂ := (a : ℂ) - (x : ℂ) - (y : ℂ) * Complex.I
  have h : |y| ≤ ‖z‖ := by
    simpa [z, Complex.mul_im] using Complex.abs_im_le_norm z
  change ‖z⁻¹‖ ≤ _
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hy) h

/-- Multiplication by height cancels the possible resolvent singularity. -/
theorem abs_height_mul_norm_helfferScalarResolvent_le_one (a x y : ℝ) :
    |y| * ‖helfferScalarResolvent a x y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  · calc
      _ ≤ |y| * |y|⁻¹ := mul_le_mul_of_nonneg_left
        (norm_helfferScalarResolvent_le_inv_height a x hy) (abs_nonneg y)
      _ = 1 := mul_inv_cancel₀ (abs_pos.mpr hy).ne'

/-- A cutoff equal to one near zero has zero derivative there. -/
theorem deriv_helfferCutoff_eq_zero {χ : ℝ → ℝ} {e y : ℝ}
    (hχ : ∀ y ∈ Ioo (-e) e, χ y = 1) (hy : |y| < e) :
    deriv χ y = 0 := by
  have hmem : ∀ᶠ z in 𝓝 y, z ∈ Ioo (-e) e := isOpen_Ioo.mem_nhds (abs_lt.mp hy)
  have hev : χ =ᶠ[𝓝 y] fun _ => 1 := hmem.mono hχ
  rw [hev.deriv_eq, deriv_const]

/-- A uniform pointwise majorant for the full scalar resolvent integrand. -/
theorem norm_helfferDbarTwice_mul_resolvent_le {f χ : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hχ : ∀ y, |y| < e → deriv χ y = 0) (a x y : ℝ) :
    ‖helfferDbarTwice f χ x y * helfferScalarResolvent a x y‖ ≤
      |deriv (deriv f) x| * |χ y| +
        |f x| * (|deriv χ y| / e) + |deriv f x| * |deriv χ y| := by
  let R := helfferScalarResolvent a x y
  let U : ℂ := Complex.I * (y : ℂ) * (Complex.ofReal (deriv (deriv f) x)) * (χ y : ℂ) * R
  let V : ℂ := Complex.I * (f x : ℂ) * (Complex.ofReal (deriv χ y)) * R
  let W : ℂ := Complex.I * ((y : ℂ) * Complex.I * (Complex.ofReal (deriv f x))) *
    (Complex.ofReal (deriv χ y)) * R
  have hsum : helfferDbarTwice f χ x y * R = U + V + W := by
    dsimp only [helfferDbarTwice, U, V, W]
    ring
  have hR : |y| * ‖R‖ ≤ 1 := abs_height_mul_norm_helfferScalarResolvent_le_one a x y
  have hRd : |deriv χ y| * ‖R‖ ≤ |deriv χ y| / e := by
    by_cases hy : |y| < e
    · simp [hχ y hy]
    · have hye : e ≤ |y| := le_of_not_gt hy
      have hy₀ : y ≠ 0 := abs_pos.mp (he.trans_le hye)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((norm_helfferScalarResolvent_le_inv_height a x hy₀).trans (inv_anti₀ he hye))
        (abs_nonneg _)
  have hU : ‖U‖ ≤ |deriv (deriv f) x| * |χ y| := by
    calc
      _ = (|deriv (deriv f) x| * |χ y|) * (|y| * ‖R‖) := by
        simp only [U, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hR (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hV : ‖V‖ ≤ |f x| * (|deriv χ y| / e) := by
    calc
      _ = |f x| * (|deriv χ y| * ‖R‖) := by
        simp only [V, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRd (abs_nonneg _)
  have hW : ‖W‖ ≤ |deriv f x| * |deriv χ y| := by
    calc
      _ = (|deriv f x| * |deriv χ y|) * (|y| * ‖R‖) := by
        simp only [W, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hR (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  change ‖helfferDbarTwice f χ x y * R‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hU hV)) hW)

/-- The integrable majorant for the almost-analytic scalar integrand, uniform
in the spectral parameter. -/
def helfferDbarTwiceMajorant (f χ : ℝ → ℝ) (e x y : ℝ) : ℝ :=
  |deriv (deriv f) x| * |χ y| +
    |f x| * (|deriv χ y| / e) + |deriv f x| * |deriv χ y|

/-- The majorant separates into products of one-dimensional integrable functions. -/
theorem integrable_helfferDbarTwiceMajorant {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hfs : HasCompactSupport f)
    (hχs : HasCompactSupport χ) (e : ℝ) :
    Integrable (fun p : ℝ × ℝ => helfferDbarTwiceMajorant f χ e p.1 p.2) := by
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv f) from hf')).2.2.continuous
  have hχ' : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) χ from hχ)).2.2.continuous
  have hFi : Integrable (fun x => |(f) x|) volume := (hf.continuous.integrable_of_hasCompactSupport hfs).abs
  have hF'i : Integrable (fun x => |(deriv f) x|) volume := (hf'.continuous.integrable_of_hasCompactSupport hfs.deriv).abs
  have hF''i : Integrable (fun x => |(deriv (deriv f)) x|) volume := (hf''.integrable_of_hasCompactSupport hfs.deriv.deriv).abs
  have hχi : Integrable (fun x => |(χ) x|) volume := (hχ.continuous.integrable_of_hasCompactSupport hχs).abs
  have hχ'i : Integrable (fun x => |(deriv χ) x|) volume := (hχ'.integrable_of_hasCompactSupport hχs.deriv).abs
  rw [Measure.volume_eq_prod]
  exact ((hF''i.mul_prod hχi).add (hFi.mul_prod (hχ'i.div_const e))).add
    (hF'i.mul_prod hχ'i)

/-- Compactly supported tests with a cutoff constant near the real axis have an
absolutely integrable scalar resolvent representation on the whole plane. -/
theorem integrable_helfferDbarTwice_mul_resolvent {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hfs : HasCompactSupport f)
    (hχs : HasCompactSupport χ) {e : ℝ} (he : 0 < e)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2 *
      helfferScalarResolvent a p.1 p.2) := by
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv f) from hf')).2.2.continuous
  have hχ' : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) χ from hχ)).2.2.continuous
  have hmeas : Measurable (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2 *
      helfferScalarResolvent a p.1 p.2) := by
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    unfold helfferDbarTwice helfferScalarResolvent
    fun_prop
  exact (integrable_helfferDbarTwiceMajorant hf hχ hfs hχs e).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun p =>
    norm_helfferDbarTwice_mul_resolvent_le he (fun y hy => deriv_helfferCutoff_eq_zero hflat hy)
      a p.1 p.2)

end LevyProbe
