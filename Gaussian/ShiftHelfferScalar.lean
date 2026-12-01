module

public import Gaussian.ShiftHelfferRectangle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The scalar truncated Helffer–Sjöstrand identity with an explicit normalization. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The scalar resolvent with the convention used by the manuscript. -/
def helfferScalarResolvent (a x y : ℝ) : ℂ :=
  ((a : ℂ) - (x : ℂ) - (y : ℂ) * Complex.I)⁻¹

/-- The first-order almost-analytic extension with a cutoff in the imaginary coordinate. -/
def helfferAlmostAnalytic (f χ : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (χ y : ℂ) * ((f x : ℂ) + (y : ℂ) * Complex.I * (Complex.ofReal (deriv f x)))

/-- Twice the Wirtinger derivative of the almost-analytic extension. -/
def helfferDbarTwice (f χ : ℝ → ℝ) (x y : ℝ) : ℂ :=
  Complex.I * (y : ℂ) * (Complex.ofReal (deriv (deriv f) x)) * (χ y : ℂ) +
    Complex.I * ((f x : ℂ) + (y : ℂ) * Complex.I * (Complex.ofReal (deriv f x))) * (Complex.ofReal (deriv χ y))

private theorem helffer_denominator_ne (a x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (a : ℂ) - (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  simp [Complex.mul_im, hy] at him

private theorem hasDerivAt_helffer_ofReal (x : ℝ) :
    HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
  change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM (1 : ℝ)) x
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)

private theorem hasDerivAt_helfferScalarResolvent_x (a x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z => helfferScalarResolvent a z y) (helfferScalarResolvent a x y ^ 2) x := by
  have hd : HasDerivAt (fun z : ℝ => (a : ℂ) - (z : ℂ) - (y : ℂ) * Complex.I) (-1) x := by
    simpa only [zero_sub, sub_zero] using
      HasDerivAt.fun_sub
        (HasDerivAt.fun_sub (hasDerivAt_const x (a : ℂ)) (hasDerivAt_helffer_ofReal x))
        (hasDerivAt_const x ((y : ℂ) * Complex.I))
  simpa only [helfferScalarResolvent, neg_neg, one_div, inv_pow] using
    (hd.fun_inv (helffer_denominator_ne a x hy))

/-- The scalar pole differentiated with respect to the real height. -/
theorem hasDerivAt_helfferScalarResolvent_y (a x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (helfferScalarResolvent a x) (Complex.I * helfferScalarResolvent a x y ^ 2) y := by
  have hd : HasDerivAt (fun z : ℝ => (a : ℂ) - (x : ℂ) - (z : ℂ) * Complex.I)
      (-Complex.I) y := by
    simpa only [one_mul, zero_sub] using
      HasDerivAt.fun_sub (hasDerivAt_const y ((a : ℂ) - (x : ℂ)))
        ((hasDerivAt_helffer_ofReal y).mul_const Complex.I)
  change HasDerivAt (fun z => helfferScalarResolvent a x z)
    (Complex.I * helfferScalarResolvent a x y ^ 2) y
  simpa only [helfferScalarResolvent, neg_neg, div_eq_mul_inv, inv_pow] using
    (hd.fun_inv (helffer_denominator_ne a x hy))

private theorem continuousOn_helfferScalarResolvent (a : ℝ) {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => helfferScalarResolvent a p.1 p.2) S := by
  have hc : Continuous (fun p : ℝ × ℝ => (a : ℂ) - (p.1 : ℂ) - (p.2 : ℂ) * Complex.I) :=
    by fun_prop
  exact hc.continuousOn.inv₀ (fun p hp => helffer_denominator_ne a p.1 (hS p hp))

private theorem hasDerivAt_helffer_ofReal_comp {g : ℝ → ℝ} {d x : ℝ}
    (hg : HasDerivAt g d x) : HasDerivAt (fun z => (g z : ℂ)) (d : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

/-- The scalar resolvent integral above a positive height equals its bottom
boundary term. The exact full-plane factor follows by reflection at the real axis. -/
theorem integral_helfferDbarTwice_resolvent_rectangle
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (a : ℝ) {l r e H : ℝ} (hlr : l ≤ r) (he : 0 < e) (heH : e ≤ H)
    (hfl : f l = 0) (hfr : f r = 0) (hfdl : deriv f l = 0) (hfdr : deriv f r = 0)
    (hχH : χ H = 0) :
    (∫ p in Icc l r ×ˢ Icc e H,
      (helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2).re) =
      ∫ x in Icc l r, (helfferAlmostAnalytic f χ x e * helfferScalarResolvent a x e).im := by
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv f) from hf')).2.2.continuous
  have hχ' : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) χ from hχ)).2.2.continuous
  let A := helfferAlmostAnalytic f χ
  let R := helfferScalarResolvent a
  let dx (x y : ℝ) : ℂ :=
    (χ y : ℂ) * ((Complex.ofReal (deriv f x)) + (y : ℂ) * Complex.I * (Complex.ofReal (deriv (deriv f) x)))
  let dy (x y : ℝ) : ℂ :=
    (Complex.ofReal (deriv χ y)) * ((f x : ℂ) + (y : ℂ) * Complex.I * (Complex.ofReal (deriv f x))) +
      (χ y : ℂ) * (Complex.I * (Complex.ofReal (deriv f x)))
  let u (x y : ℝ) := (A x y * R x y).re
  let v (x y : ℝ) := (A x y * R x y).im
  let ux (x y : ℝ) := (dx x y * R x y + A x y * R x y ^ 2).re
  let vy (x y : ℝ) := (dy x y * R x y + A x y * (Complex.I * R x y ^ 2)).im
  have hx (x y : ℝ) : HasDerivAt (fun z => A z y) (dx x y) x := by
    have d₁ := hasDerivAt_helffer_ofReal_comp ((hf.differentiable (by norm_num) x).hasDerivAt)
    have d₂ := hasDerivAt_helffer_ofReal_comp ((hf'.differentiable (by norm_num) x).hasDerivAt)
    exact HasDerivAt.const_mul (χ y : ℂ)
      (HasDerivAt.fun_add d₁ (HasDerivAt.const_mul ((y : ℂ) * Complex.I) d₂))
  have hy (x y : ℝ) : HasDerivAt (A x) (dy x y) y := by
    have d₁ := hasDerivAt_helffer_ofReal_comp ((hχ.differentiable (by norm_num) y).hasDerivAt)
    have d₂ : HasDerivAt (fun z : ℝ => (f x : ℂ) + (z : ℂ) * Complex.I *
        (Complex.ofReal (deriv f x))) (Complex.I * (Complex.ofReal (deriv f x))) y := by
      simpa only [zero_add, one_mul] using HasDerivAt.fun_add (hasDerivAt_const y (f x : ℂ))
        (((hasDerivAt_helffer_ofReal y).mul_const Complex.I).mul_const (Complex.ofReal (deriv f x)))
    exact d₁.fun_mul d₂
  have hcR : ContinuousOn (Function.uncurry R) (Icc l r ×ˢ Icc e H) :=
    continuousOn_helfferScalarResolvent a (fun _ hp => (he.trans_le hp.2.1).ne')
  have hcA : Continuous (Function.uncurry A) := by
    change Continuous (fun p : ℝ × ℝ =>
      (χ p.2 : ℂ) * ((f p.1 : ℂ) + (p.2 : ℂ) * Complex.I * (Complex.ofReal (deriv f p.1))))
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hcdx : Continuous (Function.uncurry dx) := by
    change Continuous (fun p : ℝ × ℝ =>
      (χ p.2 : ℂ) * ((Complex.ofReal (deriv f p.1)) + (p.2 : ℂ) * Complex.I * (Complex.ofReal (deriv (deriv f) p.1))))
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hcdy : Continuous (Function.uncurry dy) := by
    change Continuous (fun p : ℝ × ℝ =>
      (Complex.ofReal (deriv χ p.2)) * ((f p.1 : ℂ) + (p.2 : ℂ) * Complex.I * (Complex.ofReal (deriv f p.1))) +
        (χ p.2 : ℂ) * (Complex.I * (Complex.ofReal (deriv f p.1))))
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hcux : ContinuousOn (Function.uncurry ux) (Icc l r ×ˢ Icc e H) :=
    Complex.continuous_re.comp_continuousOn
      ((hcdx.continuousOn.mul hcR).add (hcA.continuousOn.mul (hcR.pow 2)))
  have hcvy : ContinuousOn (Function.uncurry vy) (Icc l r ×ˢ Icc e H) :=
    Complex.continuous_im.comp_continuousOn
      ((hcdy.continuousOn.mul hcR).add (hcA.continuousOn.mul (continuousOn_const.mul (hcR.pow 2))))
  have du (y : ℝ) (hy₀ : y ∈ Icc e H) (x : ℝ) :
      HasDerivAt (fun z => u z y) (ux x y) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hx x y).fun_mul (hasDerivAt_helfferScalarResolvent_x a x (he.trans_le hy₀.1).ne'))
  have dv (x y : ℝ) (hy₀ : y ∈ Icc e H) :
      HasDerivAt (v x) (vy x y) y :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      ((hy x y).fun_mul (hasDerivAt_helfferScalarResolvent_y a x (he.trans_le hy₀.1).ne'))
  have hGreen := integral_rectangle_sub_partial_eq_boundary hlr heH hcux hcvy
    (fun y hy₀ x _ => du y hy₀ x) (fun x _ y hy₀ => dv x y hy₀)
  have hD (x y : ℝ) :
      helfferDbarTwice f χ x y = dx x y + Complex.I * dy x y := by
    dsimp only [helfferDbarTwice, dx, dy]
    linear_combination -(χ y : ℂ) * Complex.ofReal (deriv f x) * Complex.I_mul_I
  have hIdentity (x y : ℝ) :
      ux x y - vy x y = (helfferDbarTwice f χ x y * R x y).re := by
    have hmulI : (Complex.I * dy x y * R x y).re = -(dy x y * R x y).im := by
      rw [mul_assoc]
      simp [Complex.mul_re]
    rw [hD, add_mul, Complex.add_re, hmulI]
    change (dx x y * R x y + A x y * R x y ^ 2).re -
      (dy x y * R x y + A x y * (Complex.I * R x y ^ 2)).im =
      (dx x y * R x y).re + (-(dy x y * R x y).im)
    have hIim (z : ℂ) : (Complex.I * z).im = z.re := by simp [Complex.mul_im]
    rw [show A x y * (Complex.I * R x y ^ 2) = Complex.I * (A x y * R x y ^ 2) by ring,
      Complex.add_re, Complex.add_im, hIim]
    ring
  have hu₁ (y : ℝ) : u l y = 0 := by simp [u, A, helfferAlmostAnalytic, hfl, hfdl]
  have hu₂ (y : ℝ) : u r y = 0 := by simp [u, A, helfferAlmostAnalytic, hfr, hfdr]
  have hv₁ (x : ℝ) : v x H = 0 := by simp [v, A, helfferAlmostAnalytic, hχH]
  rw [← show (fun p : ℝ × ℝ => ux p.1 p.2 - vy p.1 p.2) =
    (fun p => (helfferDbarTwice f χ p.1 p.2 * R p.1 p.2).re) from
      funext fun p => hIdentity p.1 p.2]
  simpa only [hu₁, hu₂, hv₁, sub_zero, zero_sub, integral_zero, integral_neg, neg_neg, v, A, R]
    using hGreen

end LevyProbe
