module

public import Gaussian.ShiftSmoothCutoff
public import Gaussian.ShiftHelfferScalar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vertical cutoff derivative is supported only at very high spectral height. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The two terms in the almost-analytic differential containing the
vertical derivative of the altitude cutoff. -/
def helfferDbarTwiceVertical (f χ : ℝ → ℝ) (x y : ℝ) : ℂ :=
  Complex.I*((f x:ℂ)+(y:ℂ)*Complex.I*Complex.ofReal (deriv f x))*Complex.ofReal (deriv χ y)

theorem helfferDbarTwice_eq_horizontal_add_vertical (f χ : ℝ → ℝ) (x y : ℝ) :
    helfferDbarTwice f χ x y =
      Complex.I*(y:ℂ)*Complex.ofReal (deriv (deriv f) x)*(χ y:ℂ)+helfferDbarTwiceVertical f χ x y := rfl

/-- Both signs of the vertical derivative have a common absolute
integral bound, uniformly in the cutoff radius. -/
theorem exists_integral_abs_deriv_scaledShiftCutoff_le :
    ∃ D : ℝ, 0 < D ∧ ∀ R > 0,
      Integrable (fun y => |deriv (scaledShiftCutoff R) y|) ∧
      (∫ y, |deriv (scaledShiftCutoff R) y|) ≤ D := by
  obtain ⟨C,hC,hBound⟩ := exists_deriv_scaledShiftCutoff_le
  refine ⟨4*C,by positivity,?_⟩
  intro R hR
  let φ (y : ℝ) := |deriv (scaledShiftCutoff R) y|
  have hDeriv : Continuous (deriv (scaledShiftCutoff R)) :=
    ((contDiff_scaledShiftCutoff R).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one
  have hComp : HasCompactSupport (deriv (scaledShiftCutoff R)) := (hasCompactSupport_scaledShiftCutoff hR).deriv
  have hInt : Integrable φ := hDeriv.abs.integrable_of_hasCompactSupport hComp.abs
  refine ⟨hInt,?_⟩
  have hSupport : ∀ y ∉ Icc (-(2*R)) (2*R), φ y = 0 := by
    intro y hy
    have hz : deriv (scaledShiftCutoff R) y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hy' => hy (tsupport_scaledShiftCutoff_subset hR (tsupport_deriv_subset hy')))
    simp only [φ,hz,abs_zero]
  change (∫ y, φ y) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupport,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -(2*R) ≤ 2*R by linarith only [hR])]
  calc
    _ ≤ ∫ _ in (-(2*R))..(2*R), C/R :=
      intervalIntegral.integral_mono_on (by linarith only [hR]) hInt.intervalIntegrable intervalIntegrable_const
        (fun y _ => hBound R hR y)
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      field_simp [hR.ne']
      ring

/-- A kernel with inverse-height power at least one only sees the
vertical terms on the high annulus. The size of a growing test enters
through its absolute integral bound and costs exactly one radius. -/
theorem exists_norm_integral_helfferDbarTwiceVertical_scaledCutoff_le :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {R β B C : ℝ}, 0 < R → 1 ≤ β → 0 ≤ B → 0 ≤ C →
      ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → Integrable f → Integrable (deriv f) →
      (∫ x, |f x|) ≤ B*R → (∫ x, |deriv f x|) ≤ B →
      ∀ (K : ℂ → ℂ), Measurable K →
      (∀ x y : ℝ, R ≤ |y| → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*|y|^(-β)) →
      let F (p : ℝ × ℝ) := helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2 *
        K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
      Integrable F ∧ ‖∫ p, F p‖ ≤ K₀*B*C*R^(1-β) := by
  obtain ⟨D,hD,hCutoff⟩ := exists_integral_abs_deriv_scaledShiftCutoff_le
  refine ⟨2*D,by positivity,?_⟩
  intro R β B C hR hβ hB hC f hf hfInt hDfInt hF hDf K hK hPoint F
  let χ := scaledShiftCutoff R
  let χd (y : ℝ) := |deriv χ y|
  let major (x : ℝ) := C*(|f x| * R^(-β)+|deriv f x| * R^(1-β))
  have hMajor : Integrable major := ((hfInt.abs.mul_const _).add (hDfInt.abs.mul_const _)).const_mul C
  obtain ⟨hDInt,hDNorm⟩ := hCutoff R hR
  have hProd : Integrable (fun p : ℝ × ℝ => major p.1*χd p.2) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact hMajor.mul_prod hDInt
  have hDom (p : ℝ × ℝ) : ‖F p‖ ≤ major p.1*χd p.2 := by
    rcases p with ⟨x,y⟩
    by_cases hSmall : |y| < R
    · have hz : deriv χ y = 0 := by
        change deriv (scaledShiftCutoff R) y = 0
        rw [(eventuallyEq_one_scaledShiftCutoff hR hSmall).deriv_eq,deriv_const]
      simp only [F,helfferDbarTwiceVertical,χd,show deriv (scaledShiftCutoff R) y = 0 from hz,
        hz,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero,abs_zero,le_refl]
    have hy : 0 < |y| := hR.trans_le (le_of_not_gt hSmall)
    have hPower₀ : |y|^(-β) ≤ R^(-β) :=
      Real.rpow_le_rpow_of_nonpos hR (le_of_not_gt hSmall) (by linarith only [hβ])
    have hPower₁ : |y| * |y|^(-β) ≤ R^(1-β) := by
      nth_rw 1 [← Real.rpow_one |y|]
      rw [← Real.rpow_add hy,sub_eq_add_neg]
      exact Real.rpow_le_rpow_of_nonpos hR (le_of_not_gt hSmall) (sub_nonpos.mpr hβ)
    have hNumerator : ‖(f x:ℂ)+(y:ℂ)*Complex.I*Complex.ofReal (deriv f x)‖ ≤ |f x|+|y| * |deriv f x| :=
      (norm_add_le _ _).trans_eq (by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs])
    change ‖helfferDbarTwiceVertical f χ x y*K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ _
    rw [helfferDbarTwiceVertical,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ ((|f x|+|y| * |deriv f x|)*χd y)*(C*|y|^(-β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hNumerator (abs_nonneg _)) (hPoint x y (le_of_not_gt hSmall))
          (norm_nonneg _) (by unfold χd; positivity)
      _ = C*(|f x| * |y|^(-β)+|deriv f x| * (|y| * |y|^(-β)))*χd y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hPower₀ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hPower₁ (abs_nonneg _))) hC) (abs_nonneg _)
  have hFMeas : Measurable F := by
    have hX : Measurable (fun p : ℝ × ℝ => (p.1:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fst
    have hY : Measurable (fun p : ℝ × ℝ => (p.2:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_snd
    have hf₀ : Measurable (fun p : ℝ × ℝ => (f p.1:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hf.continuous.measurable.comp measurable_fst)
    have hf₁ : Measurable (fun p : ℝ × ℝ => Complex.ofReal (deriv f p.1)) :=
      Complex.continuous_ofReal.measurable.comp (hf.continuous_deriv_one.measurable.comp measurable_fst)
    have hDχ : Continuous (deriv (scaledShiftCutoff R)) :=
      ((contDiff_scaledShiftCutoff R).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one
    have hχ₁ : Measurable (fun p : ℝ × ℝ => Complex.ofReal (deriv (scaledShiftCutoff R) p.2)) :=
      Complex.continuous_ofReal.measurable.comp (hDχ.measurable.comp measurable_snd)
    exact (((measurable_const.mul (hf₀.add ((hY.mul measurable_const).mul hf₁))).mul hχ₁).mul
      (hK.comp (hX.add (hY.mul measurable_const))))
  have hFInt : Integrable F := hProd.mono' hFMeas.aestronglyMeasurable (ae_of_all _ hDom)
  refine ⟨hFInt,?_⟩
  have hMain : ‖∫ p, F p‖ ≤ ∫ p : ℝ × ℝ, major p.1*χd p.2 :=
    norm_integral_le_of_norm_le hProd (ae_of_all _ hDom)
  have hMom : (∫ x, major x) ≤ 2*C*B*R^(1-β) := by
    unfold major
    rw [integral_const_mul,integral_add (hfInt.abs.mul_const _) (hDfInt.abs.mul_const _),
      integral_mul_const,integral_mul_const]
    have hScale : R*R^(-β) = R^(1-β) := by
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hR,sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hF (Real.rpow_nonneg hR.le _))
      (mul_le_mul_of_nonneg_right hDf (Real.rpow_nonneg hR.le _))) hC).trans_eq ?_
    rw [mul_assoc B R, hScale]
    ring
  change ‖∫ p, F p‖ ≤ _
  refine hMain.trans ?_
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul]
  exact (mul_le_mul hMom hDNorm (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- For the centered inverse-square resolvent envelope, the two
vertical cutoff terms have the exact reciprocal-radius error. -/
theorem exists_norm_integral_helfferDbarTwiceVertical_scaledCutoff_inv_sq_le :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {R B C : ℝ}, 0 < R → 0 ≤ B → 0 ≤ C →
      ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → Integrable f → Integrable (deriv f) →
      (∫ x, |f x|) ≤ B*R → (∫ x, |deriv f x|) ≤ B →
      ∀ (K : ℂ → ℂ), Measurable K →
      (∀ x y : ℝ, R ≤ |y| → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C/|y|^2) →
      let F (p : ℝ × ℝ) := helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2 *
        K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
      Integrable F ∧ ‖∫ p, F p‖ ≤ K₀*B*C/R := by
  obtain ⟨K₀,hK₀,hBound⟩ := exists_norm_integral_helfferDbarTwiceVertical_scaledCutoff_le
  refine ⟨K₀,hK₀,?_⟩
  intro R B C hR hB hC f hf hfInt hDfInt hF hDf K hK hPoint F
  have hP (x y : ℝ) (hy : R ≤ |y|) :
      ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*|y|^(-(2:ℝ)) := by
    rw [Real.rpow_neg (abs_nonneg y),Real.rpow_two,← div_eq_mul_inv]
    exact hPoint x y hy
  have h := hBound hR (by norm_num : (1:ℝ) ≤ 2) hB hC hf hfInt hDfInt hF hDf K hK hP
  simpa only [show (1:ℝ)-2=-1 by norm_num,Real.rpow_neg_one R,div_eq_mul_inv] using h

end LevyProbe
