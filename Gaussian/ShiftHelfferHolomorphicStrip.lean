module

public import Gaussian.ShiftHelfferStripIBP
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Applying the strip identity to a holomorphic resolvent-error function. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The Helffer–Sjöstrand strip identity for a genuinely holomorphic
function of the complex spectral parameter, including the upper edge. -/
theorem integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_on
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[r,H]], (x : ℂ)+(y : ℂ)*Complex.I ∈ S)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S) :
    let K (x y : ℝ) := F ((x : ℂ) + (y : ℂ)*Complex.I)
    (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
      (∫ y in r..H, ∫ x in a..b,
        ((χ y : ℂ) * Complex.ofReal (deriv f x) +
          Complex.I * Complex.ofReal (deriv χ y) * (f x : ℂ)) * K x y) +
      ((r * χ r : ℝ) : ℂ) * (∫ x in a..b, Complex.ofReal (deriv f x) * K x r) -
      ((H * χ H : ℝ) : ℂ) * ∫ x in a..b, Complex.ofReal (deriv f x) * K x H := by
  intro K
  let c (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ)*Complex.I
  let L (x y : ℝ) := deriv F (c x y)
  have hc : Continuous (uncurry c) := by
    change Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ)*Complex.I)
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hMap : MapsTo (uncurry c) ([[a,b]] ×ˢ [[r,H]]) S := fun p hp => hRect p.1 hp.1 p.2 hp.2
  have hK : ContinuousOn (uncurry K) ([[a,b]] ×ˢ [[r,H]]) :=
    hF.continuousOn.comp hc.continuousOn hMap
  have hL : ContinuousOn (uncurry L) ([[a,b]] ×ˢ [[r,H]]) :=
    (hF.analyticOnNhd hS).deriv.continuousOn.comp hc.continuousOn hMap
  have hC (x : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have hDeriv (x y : ℝ) (hx : x ∈ [[a,b]]) (hy : y ∈ [[r,H]]) : HasDerivAt F (L x y) (c x y) :=
    ((hF (c x y) (hRect x hx y hy)).differentiableAt (hS.mem_nhds (hRect x hx y hy))).hasDerivAt
  have hX (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[r,H]]) :
      HasDerivAt (fun u => K u y) (L x y) x := by
    have hD := ((hDeriv x y hx hy).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      ((hC x).add_const ((y : ℂ)*Complex.I))
    simpa only [K, c, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hD
  have hY (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[r,H]]) :
      HasDerivAt (K x) (Complex.I * L x y) y := by
    have hD := ((hDeriv x y hx hy).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
      (((hC y).mul_const Complex.I).const_add (x : ℂ))
    simpa only [K, c, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hD
  exact integral_interval_helfferDbarTwice_mul_of_cauchyRiemann_both_edges hf hχ hab ha hb hK hL hX hY

/-- The Helffer–Sjöstrand strip identity when holomorphy holds on the
entire nonreal plane. -/
theorem integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hNonreal : ∀ y ∈ [[r,H]], y ≠ 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let K (x y : ℝ) := F ((x : ℂ) + (y : ℂ)*Complex.I)
    (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
      (∫ y in r..H, ∫ x in a..b,
        ((χ y : ℂ) * Complex.ofReal (deriv f x) +
          Complex.I * Complex.ofReal (deriv χ y) * (f x : ℂ)) * K x y) +
      ((r * χ r : ℝ) : ℂ) * (∫ x in a..b, Complex.ofReal (deriv f x) * K x r) -
      ((H * χ H : ℝ) : ℂ) * ∫ x in a..b, Complex.ofReal (deriv f x) * K x H := by
  apply integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges_on hf hχ hab ha hb
    ((isClosed_eq Complex.continuous_im continuous_const).isOpen_compl) _ hF
  intro x _ y hy
  simpa [Complex.mul_im] using hNonreal y hy

/-- The Helffer–Sjöstrand strip identity for a genuinely holomorphic
function of the complex spectral parameter. -/
theorem integral_interval_helfferDbarTwice_mul_of_holomorphic
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hNonreal : ∀ y ∈ [[r,H]], y ≠ 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hH : χ H = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let K (x y : ℝ) := F ((x : ℂ) + (y : ℂ)*Complex.I)
    (∫ y in r..H, ∫ x in a..b, helfferDbarTwice f χ x y * K x y) =
      (∫ y in r..H, ∫ x in a..b,
        ((χ y : ℂ) * Complex.ofReal (deriv f x) +
          Complex.I * Complex.ofReal (deriv χ y) * (f x : ℂ)) * K x y) +
      ((r * χ r : ℝ) : ℂ) * ∫ x in a..b, Complex.ofReal (deriv f x) * K x r := by
  simpa only [hH,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero] using
    integral_interval_helfferDbarTwice_mul_of_holomorphic_both_edges hf hχ hab hNonreal ha hb hF

end LevyProbe
