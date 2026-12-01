module

public import Gaussian.DeformedShiftVarianceContourActual
public import Gaussian.DeformedShiftVarianceContourBoundaryProduct
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Horizontal integration by parts on one entire signed rectangle, with
the vertical endpoint terms retained for the variance error estimates. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem continuous_uncurry_helfferDbarTwice {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) :
    Continuous (uncurry (helfferDbarTwice f χ)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf2 : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) (deriv f) from hf1)).2.2.continuous
  have hχ1 : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) χ from hχ)).2.2.continuous
  have := hf.continuous
  have := hf1.continuous
  have := hχ.continuous
  unfold uncurry helfferDbarTwice
  fun_prop

theorem integral_helfferDbarTwice_mul_deriv_holomorphic_rectangle
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h : ℝ} (hab : a ≤ b) (hNonreal : ∀ y ∈ Icc r h, y ≠ 0)
    {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P {z | z.im ≠ 0}) :
    let chart (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let A := helfferDbarTwice f χ
    (∫ p in Icc a b ×ˢ Icc r h, A p.1 p.2*deriv P (chart p.1 p.2)) =
      (∫ y in Icc r h, A b y*P (chart b y)-A a y*P (chart a y)) -
        ∫ p in Icc a b ×ˢ Icc r h, helfferDbarTwice (deriv f) χ p.1 p.2*P (chart p.1 p.2) := by
  intro chart A
  let S := {z : ℂ | z.im ≠ 0}
  let D := Icc a b ×ˢ Icc r h
  let c (p : ℝ × ℝ) := chart p.1 p.2
  let K (p : ℝ × ℝ) := A p.1 p.2*deriv P (c p)
  let L (p : ℝ × ℝ) := helfferDbarTwice (deriv f) χ p.1 p.2*P (c p)
  let E (y : ℝ) := A b y*P (chart b y)-A a y*P (chart a y)
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc r h)
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hF : DifferentiableOn ℂ (deriv P) S := (hP.analyticOnNhd hS).deriv.differentiableOn
  have hChart : Continuous c := by unfold c chart; fun_prop
  have hMap : MapsTo c D S := by
    intro p hp
    simpa [c,chart,S,Complex.mul_im] using hNonreal p.2 hp.2
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hA : Continuous (uncurry A) := continuous_uncurry_helfferDbarTwice hf₂ hχ
  have hD : Continuous (uncurry (helfferDbarTwice (deriv f) χ)) :=
    continuous_uncurry_helfferDbarTwice hdf hχ
  have hKI : Integrable K (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hA.continuousOn.mul (hF.continuousOn.comp hChart.continuousOn hMap)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hLI : Integrable L (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hD.continuousOn.mul (hP.continuousOn.comp hChart.continuousOn hMap)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hVE (x : ℝ) : ContinuousOn (fun y => A x y*P (chart x y)) (Icc r h) := by
    have hX : Continuous (fun y => chart x y) := hChart.comp (continuous_const.prodMk continuous_id)
    exact (hA.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hP.continuousOn.comp hX.continuousOn (fun y hy => by
        simpa [chart,S,Complex.mul_im] using hNonreal y hy))
  have hEI : Integrable E ν :=
    ((hVE b).sub (hVE a)).integrableOn_compact isCompact_Icc
  have hPt (y : ℝ) (hy : y ∈ Icc r h) : (∫ x, K (x,y) ∂μ) = E y-∫ x, L (x,y) ∂μ := by
    exact integral_Icc_helfferDbarTwice_mul_deriv_holomorphic (χ:=χ) hf hab (hNonreal y hy) hP
  have hProd : volume.restrict D = μ.prod ν := by
    dsimp only [D,μ,ν]
    rw [Measure.prod_restrict,Measure.volume_eq_prod]
  change (∫ p, K p ∂(volume.restrict D)) =
    (∫ y, E y ∂ν)-(∫ p, L p ∂(volume.restrict D))
  rw [hProd,integral_prod_symm K hKI,integral_prod_symm L hLI,
    ← integral_sub hEI (MeasureTheory.Integrable.integral_prod_right hLI)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact hPt y hy

/-- The endpoint primitive in the horizontal integration by parts. -/
def deformedShiftVarianceContourEndpoint {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (a b r h : ℝ) (z : ℂ) : ℂ :=
  ∫ y in Icc r h,
    helfferDbarTwice f χ b y *
      deformedShiftVarianceContourPrimitive u t z ((b:ℂ)+(y:ℂ)*Complex.I) -
      helfferDbarTwice f χ a y *
        deformedShiftVarianceContourPrimitive u t z ((a:ℂ)+(y:ℂ)*Complex.I)

theorem integral_helfferDbarTwice_mul_deformedShiftVarianceContourActual_rectangle
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h : ℝ} (hab : a ≤ b) (hNonreal : ∀ y ∈ Icc r h, y ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let D := Icc a b ×ˢ Icc r h
    (∫ p in D, helfferDbarTwice f χ p.1 p.2*deformedShiftVarianceContourActual u t z (chart p)) =
      deformedShiftVarianceContourEndpoint u t f χ a b r h z -
        ∫ p in D, helfferDbarTwice (deriv f) χ p.1 p.2*
          deformedShiftVarianceContourPrimitive u t z (chart p) := by
  intro chart D
  let P := deformedShiftVarianceContourPrimitive u t z
  let S : Set ℂ := {w | w.im ≠ 0}
  have hJoint := (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1
  have hP : DifferentiableOn ℂ P S :=
    hJoint.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ hw => ⟨hz,hw⟩)
  refine Eq.trans ?_ (integral_helfferDbarTwice_mul_deriv_holomorphic_rectangle hf hχ hab hNonreal hP)
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have h := deformedShiftVarianceContourActual_eq_deriv hn u ht hz
    (show (chart p).im ≠ 0 by simpa [chart,Complex.mul_im] using hNonreal p.2 hp.2)
  change helfferDbarTwice f χ p.1 p.2 * deformedShiftVarianceContourActual u t z (chart p) =
    helfferDbarTwice f χ p.1 p.2 * deriv P (chart p)
  rw [h]

end LevyProbe
