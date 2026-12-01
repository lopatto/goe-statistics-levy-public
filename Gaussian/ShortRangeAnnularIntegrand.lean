module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimates for the inverse-square generator on an annulus away from zero. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- `universalityperturbation2`: the positive-side integrand in the
short-range generator, centered at zero. -/
def shortRangeAnnularIntegrand (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (f r - f 0) / r ^ 2

/-- The spatial derivative keeps the inverse-square envelope when the
first derivative of the smoothed profile is bounded. -/
theorem hasDerivAt_shortRangeAnnularIntegrand {f f' : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : HasDerivAt f (f' r) r) :
    HasDerivAt (shortRangeAnnularIntegrand f)
      ((f' r - 2 * (f r - f 0) / r) / r ^ 2) r := by
  change HasDerivAt (fun x => (f x - f 0) / x ^ 2) _ r
  convert (hf.sub_const (f 0)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne') using 1
  norm_num
  field_simp [hr.ne']

/-- `universalityperturbation2`: differentiating the annular integrand
costs at most three times the spatial derivative envelope divided by
squared distance. -/
theorem abs_shortRangeAnnularIntegrand_deriv_le {f f' : ℝ → ℝ} {r M : ℝ}
    (hr : 0 < r) (hf : ∀ x, HasDerivAt f (f' x) x) (hBound : ∀ x, |f' x| ≤ M) :
    |(f' r - 2 * (f r - f 0) / r) / r ^ 2| ≤ 3 * M / r ^ 2 := by
  have hInc : |f r - f 0| ≤ M * r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := f) (a := 0) (b := r) (fun x _ => (hf x).hasDerivWithinAt)
      (fun x _ => (Real.norm_eq_abs (f' x)).symm ▸ hBound x) r (right_mem_Icc.mpr hr.le)
    simpa only [Real.norm_eq_abs, sub_zero] using h
  have hLocal : |2 * (f r - f 0) / r| ≤ 2 * M := by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ hr).2 (by nlinarith only [hInc])
  rw [abs_div, abs_of_nonneg (sq_nonneg r)]
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).2
    ((abs_sub _ _).trans (by linarith only [hLocal, hBound r]))

/-- `universalityperturbation2`: moving one particle by at most half the
reference radius introduces an inverse-square quadrature error. -/
theorem abs_shortRangeAnnularIntegrand_sub_le {f f' : ℝ → ℝ} {r s M ε : ℝ}
    (hr : 0 < r) (hf : ∀ x, HasDerivAt f (f' x) x) (hBound : ∀ x, |f' x| ≤ M)
    (hClose : |s - r| ≤ ε) (hSmall : ε ≤ r / 2) :
    |shortRangeAnnularIntegrand f s - shortRangeAnnularIntegrand f r| ≤
      12 * M * ε / r ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg (f' 0)).trans (hBound 0)
  have hsLo : r / 2 ≤ s := by linarith only [(abs_le.mp hClose).1, hSmall]
  have hsHi : s ≤ 3 * r / 2 := by linarith only [(abs_le.mp hClose).2, hSmall]
  have hR : r ∈ Icc (r / 2) (3 * r / 2) := ⟨by linarith, by linarith⟩
  have hS : s ∈ Icc (r / 2) (3 * r / 2) := ⟨hsLo, hsHi⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := shortRangeAnnularIntegrand f)
    (f' := fun x => (f' x - 2 * (f x - f 0) / x) / x ^ 2)
    (C := 12 * M / r ^ 2) (fun x hx =>
      (hasDerivAt_shortRangeAnnularIntegrand (by linarith only [hx.1, hr]) (hf x)).hasDerivWithinAt)
    (fun x hx => by
      have hxPos : 0 < x := by linarith only [hx.1, hr]
      rw [Real.norm_eq_abs]
      calc
        _ ≤ 3 * M / x ^ 2 := abs_shortRangeAnnularIntegrand_deriv_le hxPos hf hBound
        _ = 12 * M / (2 * x) ^ 2 := by ring
        _ ≤ 12 * M / r ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr)
          exact (sq_le_sq₀ hr.le (by positivity)).mpr (by linarith only [hx.1]))
    (convex_Icc (r / 2) (3 * r / 2)) hR hS
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hClose (by positivity)).trans_eq (by ring))

end LevyProbe
