module

public import Gaussian.ShiftHelfferScalar
public import Gaussian.ShiftHelfferHolomorphicStrip
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact rectangular area-to-boundary step of LSY v4 (6.142). -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

/-- The complex rectangular divergence lemma charges the two horizontal
edges with the factor i and retains all vertical boundary terms. -/
theorem integral_rectangle_dbarTwice_eq_boundary
    {P Px Py : ℝ → ℝ → ℂ} {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hPx : ContinuousOn (uncurry Px) (Icc a b ×ˢ Icc r H))
    (hPy : ContinuousOn (uncurry Py) (Icc a b ×ˢ Icc r H))
    (hx : ∀ y ∈ Icc r H, ∀ x ∈ Icc a b, HasDerivAt (fun u => P u y) (Px x y) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc r H, HasDerivAt (P x) (Py x y) y) :
    (∫ p in Icc a b ×ˢ Icc r H, (Px p.1 p.2+Complex.I*Py p.1 p.2)) =
      (∫ y in Icc r H, P b y-P a y) +
        Complex.I*(∫ x in Icc a b, P x H-P x r) := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc r H)
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc r H) = μ.prod ν := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have hPxI : Integrable (uncurry Px) (μ.prod ν) := by
    rw [← hvol]
    exact hPx.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hPyI : Integrable (uncurry Py) (μ.prod ν) := by
    rw [← hvol]
    exact hPy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hX (y : ℝ) (hy' : y ∈ Icc r H) : (∫ x, Px x y ∂μ) = P b y-P a y := by
    have hC : ContinuousOn (fun x => Px x y) (Icc a b) :=
      hPx.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hy'⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx' => hx y hy' x (uIcc_of_le hab ▸ hx')) (hC.intervalIntegrable_of_Icc hab)
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hFTC
    exact hFTC
  have hY (x : ℝ) (hx' : x ∈ Icc a b) : (∫ y, Py x y ∂ν) = P x H-P x r := by
    have hC : ContinuousOn (Py x) (Icc r H) :=
      hPy.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx',hy⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy' => hy x hx' y (uIcc_of_le hrH ▸ hy')) (hC.intervalIntegrable_of_Icc hrH)
    rw [intervalIntegral.integral_of_le hrH,← integral_Icc_eq_integral_Ioc] at hFTC
    exact hFTC
  rw [hvol]
  change (∫ p, uncurry Px p+Complex.I*uncurry Py p ∂(μ.prod ν)) = _
  rw [integral_add hPxI (hPyI.const_mul _),integral_const_mul,
    integral_prod_symm _ hPxI,integral_prod _ hPyI]
  congr 1
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hX)
  · congr 1
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hY)

private theorem hasDerivAt_complexEmbedding {g : ℝ → ℝ} {a b : ℝ}
    (h : HasDerivAt g b a) : HasDerivAt (fun x => (g x : ℂ)) (b : ℂ) a :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a h

/-- The twice-normalized almost-analytic derivative times a holomorphic
kernel integrates exactly to the complex rectangle boundary. Either
half-plane is allowed, and the boundary trace on the cutoff remains explicit. -/
theorem integral_helfferDbarTwice_mul_holomorphic_eq_rectangle_boundary
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hNonreal : ∀ y ∈ Icc r H, y ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let K (x y : ℝ) := F ((x : ℂ)+(y : ℂ)*Complex.I)
    let P (x y : ℝ) := helfferAlmostAnalytic f χ x y*K x y
    (∫ p in Icc a b ×ˢ Icc r H, helfferDbarTwice f χ p.1 p.2*K p.1 p.2) =
      (∫ y in Icc r H, P b y-P a y)+Complex.I*(∫ x in Icc a b, P x H-P x r) := by
  intro K P
  let S := {z : ℂ | z.im ≠ 0}
  let c (x y : ℝ) := (x : ℂ)+(y : ℂ)*Complex.I
  let L (x y : ℝ) := deriv F (c x y)
  let A := helfferAlmostAnalytic f χ
  let dx (x y : ℝ) := (χ y : ℂ)*((Complex.ofReal (deriv f x))+(y : ℂ)*Complex.I*(Complex.ofReal (deriv (deriv f) x)))
  let dy (x y : ℝ) := (Complex.ofReal (deriv χ y))*((f x : ℂ)+(y : ℂ)*Complex.I*(Complex.ofReal (deriv f x)))+
    (χ y : ℂ)*(Complex.I*(Complex.ofReal (deriv f x)))
  let Px (x y : ℝ) := dx x y*K x y+A x y*L x y
  let Py (x y : ℝ) := dy x y*K x y+A x y*(Complex.I*L x y)
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) (deriv f) from hf')).2.2.continuous
  have hχ' : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) χ from hχ)).2.2.continuous
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hz (x y : ℝ) (hy : y ∈ Icc r H) : c x y ∈ S := by
    simpa [S,c,Complex.mul_im] using hNonreal y hy
  have hc : Continuous (uncurry c) := by
    change Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hMap : MapsTo (uncurry c) (Icc a b ×ˢ Icc r H) S := fun p hp => hz p.1 p.2 hp.2
  have hK : ContinuousOn (uncurry K) (Icc a b ×ˢ Icc r H) :=
    hF.continuousOn.comp hc.continuousOn hMap
  have hL : ContinuousOn (uncurry L) (Icc a b ×ˢ Icc r H) :=
    (hF.analyticOnNhd hS).deriv.continuousOn.comp hc.continuousOn hMap
  have hA : Continuous (uncurry A) := by
    change Continuous (fun p : ℝ × ℝ =>
      (χ p.2 : ℂ)*((f p.1 : ℂ)+(p.2 : ℂ)*Complex.I*(Complex.ofReal (deriv f p.1))))
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hdX : Continuous (uncurry dx) := by
    change Continuous (fun p : ℝ × ℝ =>
      (χ p.2 : ℂ)*((Complex.ofReal (deriv f p.1))+(p.2 : ℂ)*Complex.I*(Complex.ofReal (deriv (deriv f) p.1))))
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hdY : Continuous (uncurry dy) := by
    change Continuous (fun p : ℝ × ℝ =>
      (Complex.ofReal (deriv χ p.2))*((f p.1 : ℂ)+(p.2 : ℂ)*Complex.I*(Complex.ofReal (deriv f p.1)))+
        (χ p.2 : ℂ)*(Complex.I*(Complex.ofReal (deriv f p.1))))
    have := hf.continuous
    have := hf'.continuous
    have := hχ.continuous
    fun_prop
  have hPx : ContinuousOn (uncurry Px) (Icc a b ×ˢ Icc r H) :=
    (hdX.continuousOn.mul hK).add (hA.continuousOn.mul hL)
  have hPy : ContinuousOn (uncurry Py) (Icc a b ×ˢ Icc r H) :=
    (hdY.continuousOn.mul hK).add (hA.continuousOn.mul (continuousOn_const.mul hL))
  have hC (x : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have hD (x y : ℝ) (hy : y ∈ Icc r H) : HasDerivAt F (L x y) (c x y) :=
    ((hF (c x y) (hz x y hy)).differentiableAt (hS.mem_nhds (hz x y hy))).hasDerivAt
  have hKx (x y : ℝ) (hy : y ∈ Icc r H) : HasDerivAt (fun u => K u y) (L x y) x := by
    have h := ((hD x y hy).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      ((hC x).add_const ((y : ℂ)*Complex.I))
    simpa only [K,c,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  have hKy (x y : ℝ) (hy : y ∈ Icc r H) : HasDerivAt (K x) (Complex.I*L x y) y := by
    have h := ((hD x y hy).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
      (((hC y).mul_const Complex.I).const_add (x : ℂ))
    simpa only [K,c,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  have hAx (x y : ℝ) : HasDerivAt (fun u => A u y) (dx x y) x := by
    have d₁ := hasDerivAt_complexEmbedding ((hf.differentiable (by norm_num) x).hasDerivAt)
    have d₂ := hasDerivAt_complexEmbedding ((hf'.differentiable (by norm_num) x).hasDerivAt)
    exact (d₁.fun_add (d₂.const_mul ((y : ℂ)*Complex.I))).const_mul (χ y : ℂ)
  have hAy (x y : ℝ) : HasDerivAt (A x) (dy x y) y := by
    have d₁ := hasDerivAt_complexEmbedding ((hχ.differentiable (by norm_num) y).hasDerivAt)
    have d₂ : HasDerivAt (fun u : ℝ => (f x : ℂ)+(u : ℂ)*Complex.I*(Complex.ofReal (deriv f x)))
        (Complex.I*(Complex.ofReal (deriv f x))) y := by
      simpa only [zero_add,one_mul] using HasDerivAt.fun_add (hasDerivAt_const y (f x : ℂ))
        (((hC y).mul_const Complex.I).mul_const (Complex.ofReal (deriv f x)))
    exact d₁.fun_mul d₂
  have hG := integral_rectangle_dbarTwice_eq_boundary hab hrH hPx hPy
    (fun y hy x _ => (hAx x y).fun_mul (hKx x y hy))
    (fun x _ y hy => (hAy x y).fun_mul (hKy x y hy))
  have hDbar (x y : ℝ) : helfferDbarTwice f χ x y = dx x y+Complex.I*dy x y := by
    dsimp only [helfferDbarTwice,dx,dy]
    linear_combination -(χ y : ℂ)*(Complex.ofReal (deriv f x))*Complex.I_mul_I
  have hIntegrand (x y : ℝ) : helfferDbarTwice f χ x y*K x y = Px x y+Complex.I*Py x y := by
    rw [hDbar]
    dsimp only [Px,Py]
    linear_combination -(A x y*L x y)*Complex.I_mul_I
  simp_rw [hIntegrand]
  exact hG

end LevyProbe
