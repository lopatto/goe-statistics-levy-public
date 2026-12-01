module

public import Gaussian.ShiftHelfferScalar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Norms of the almost-analytic test along a fixed-height horizontal
are controlled by the corresponding real derivative norms. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

theorem norm_helfferAlmostAnalytic_le_abs_add {f χ : ℝ → ℝ} {x y : ℝ}
    (hχ : |χ y| ≤ 1) :
    ‖helfferAlmostAnalytic f χ x y‖ ≤ |f x|+|y| * |deriv f x| := by
  rw [helfferAlmostAnalytic,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hχ).trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real]
  rfl

theorem integral_norm_helfferAlmostAnalytic_horizontal_le {f χ : ℝ → ℝ}
    {a b y : ℝ} (hχ : |χ y| ≤ 1) (hf : ContDiff ℝ 1 f) :
    (∫ x in Icc a b, ‖helfferAlmostAnalytic f χ x y‖) ≤
      (∫ x in Icc a b, |f x|)+|y| * (∫ x in Icc a b, |deriv f x|) := by
  have hf' := hf.continuous_deriv_one
  have hF : Continuous (fun x => helfferAlmostAnalytic f χ x y) := by
    unfold helfferAlmostAnalytic
    have := hf.continuous
    fun_prop
  have hP : IntegrableOn (fun x => |f x|) (Icc a b) :=
    hf.continuous.abs.continuousOn.integrableOn_compact isCompact_Icc
  have hD : IntegrableOn (fun x => |deriv f x|) (Icc a b) :=
    hf'.abs.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ x in Icc a b, |f x|+|y| * |deriv f x| :=
      setIntegral_mono_on (hF.norm.continuousOn.integrableOn_compact isCompact_Icc)
        (hP.add (hD.const_mul _)) measurableSet_Icc
        (fun _ _ => norm_helfferAlmostAnalytic_le_abs_add hχ)
    _ = _ := by rw [integral_add hP (hD.const_mul _),integral_const_mul]

theorem helfferAlmostAnalytic_deriv_eq_zero_of_plateau {f χ : ℝ → ℝ} {x : ℝ}
    (h₁ : deriv f x = 0) (h₂ : deriv (deriv f) x = 0) (y : ℝ) :
    helfferAlmostAnalytic (deriv f) χ x y = 0 := by
  simp [helfferAlmostAnalytic,h₁,h₂]

end LevyProbe
