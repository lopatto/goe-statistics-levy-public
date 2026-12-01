module

public import Gaussian.DeformedShiftVarianceContourDoubleGreen
public import Gaussian.DeformedShiftVarianceContourEdges
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Two Green steps when the primitive has nonzero endpoint plateaux. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

/-- The derivative test leaves only an inner horizontal. The primitive
test keeps all four signed rectangle edges for the endpoint estimates. -/
theorem integral_integral_deformedShiftVarianceContour_eq_edges_horiz
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b r h ε H : ℝ} (hab : a ≤ b) (hrh : r ≤ h)
    (hNonreal : ∀ y ∈ Icc r h, y ≠ 0) (hε : 0 < ε) (hEH : ε ≤ H)
    (hga : g a = 0) (hga' : deriv g a = 0) (hgb : g b = 0) (hgb' : deriv g b = 0)
    (hPlus : χ H = 0) (hMinus : χ (-H) = 0)
    {K : ℂ × ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; DifferentiableOn ℂ K (S ×ˢ S)) (s : Bool) :
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let v := deformedShiftVarianceContourHeight ε s
    let edge := deformedShiftVarianceContourEdge a b r h
    let edgeInterval := deformedShiftVarianceContourEdgeInterval a b r h
    (∫ p in Icc a b ×ˢ Icc r h,
      ∫ p' in deformedShiftVarianceContourStrip a b ε H s,
        helfferDbarTwice f χ p.1 p.2 * helfferDbarTwice g χ p'.1 p'.2 * K (chart p,chart p')) =
      deformedShiftVarianceContourOrientation s *
        ∑ e : Fin 4, deformedShiftVarianceContourEdgeWeight e *
          ∫ y in Icc a b, ∫ x in edgeInterval e,
            helfferAlmostAnalytic f χ (edge e x).1 (edge e x).2 *
              helfferAlmostAnalytic g χ y v * K (chart (edge e x),chart (y,v)) := by
  intro chart v edge edgeInterval
  let S : Set ℂ := {z | z.im ≠ 0}
  let D := Icc a b ×ˢ Icc r h
  let D' := deformedShiftVarianceContourStrip a b ε H s
  let A := uncurry (helfferDbarTwice f χ)
  let T := uncurry (helfferAlmostAnalytic f χ)
  let B (w : ℝ) := helfferAlmostAnalytic g χ w v
  let c := deformedShiftVarianceContourOrientation s
  have hp (p : ℝ × ℝ) (hp : p ∈ D) : chart p ∈ S := by
    simpa [S,chart,Complex.mul_im] using hNonreal p.2 hp.2
  have hV (w : ℝ) : chart (w,v) ∈ S := by
    have hv : v ≠ 0 := by cases s <;> simp [v,deformedShiftVarianceContourHeight,hε.ne']
    simpa [chart,S,Complex.mul_im] using hv
  have hK2 {z : ℂ} (hz : z ∈ S) : DifferentiableOn ℂ (fun w => K (z,w)) S :=
    hK.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ hw => ⟨hz,hw⟩)
  have hK1 {w : ℂ} (hw : w ∈ S) : DifferentiableOn ℂ (fun z => K (z,w)) S :=
    hK.comp (differentiableOn_id.prodMk (differentiableOn_const (c:=w) (s:=S)))
      (fun _ hz => ⟨hz,hw⟩)
  have hChart : Continuous chart := by unfold chart; fun_prop
  have hB : Continuous B :=
    (continuous_uncurry_helfferAlmostAnalytic hg hχ.continuous).comp
      (continuous_id.prodMk continuous_const)
  let L (x : (ℝ × ℝ) × ℝ) := A x.1 * B x.2 * K (chart x.1,chart (x.2,v))
  have hL : ContinuousOn L (D ×ˢ Icc a b) := by
    have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hf2 : Continuous (deriv (deriv f)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) (deriv f) from hf1)).2.2.continuous
    have hχ1 : Continuous (deriv χ) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) χ from hχ)).2.2.continuous
    have hA : Continuous A := by
      have := hf.continuous
      have := hf1.continuous
      have := hχ.continuous
      unfold A uncurry helfferDbarTwice
      fun_prop
    have hC : Continuous (fun x : (ℝ × ℝ) × ℝ => (chart x.1,chart (x.2,v))) :=
      (hChart.comp continuous_fst).prodMk (hChart.comp (continuous_snd.prodMk continuous_const))
    exact (((hA.comp continuous_fst).mul (hB.comp continuous_snd)).continuousOn).mul
      (hK.continuousOn.comp hC.continuousOn (fun x hx => ⟨hp x.1 hx.1,hV x.2⟩))
  have hD : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hLInt : Integrable L ((volume.restrict D).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hL.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let L' (e : Fin 4) (x : ℝ × ℝ) := T (edge e x.2)*B x.1*K (chart (edge e x.2),chart (x.1,v))
  have hL' (e : Fin 4) : Integrable (L' e)
      ((volume.restrict (Icc a b)).prod (volume.restrict (edgeInterval e))) := by
    have hEdge : Continuous (edge e) := continuous_deformedShiftVarianceContourEdge _ _ _ _ e
    have hT : Continuous T := continuous_uncurry_helfferAlmostAnalytic hf hχ.continuous
    have hArg : Continuous (fun p : ℝ × ℝ => (chart (edge e p.2),chart (p.1,v))) :=
      (hChart.comp (hEdge.comp continuous_snd)).prodMk (hChart.comp (continuous_fst.prodMk continuous_const))
    have hK' : ContinuousOn (fun p : ℝ × ℝ => K (chart (edge e p.2),chart (p.1,v)))
        (Icc a b ×ˢ edgeInterval e) := hK.continuousOn.comp hArg.continuousOn
      (fun p hp' => ⟨hp (edge e p.2) (mem_rectangle_deformedShiftVarianceContourEdge hab hrh e hp'.2),hV p.1⟩)
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (((hT.comp (hEdge.comp continuous_snd)).mul (hB.comp continuous_fst)).continuousOn.mul hK').integrableOn_compact
      (isCompact_Icc.prod (isCompact_deformedShiftVarianceContourEdgeInterval _ _ _ _ e))
  calc
    _ = ∫ p in D, c*(∫ w in Icc a b, L (p,w)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD] with p hp'
      simp_rw [mul_assoc]
      rw [integral_const_mul,
        integral_deformedShiftVarianceContourStrip_eq_nearHorizontal hg hχ hab hε hEH
          hga hga' hgb hgb' hPlus hMinus (hK2 (hp p hp')) s]
      change A p*(c*(∫ w in Icc a b, B w*K (chart p,chart (w,v)))) = _
      rw [← mul_assoc,mul_comm (A p) c,mul_assoc,← integral_const_mul]
      simp only [L,mul_assoc]
    _ = c*(∫ w in Icc a b, ∫ p in D, L (p,w)) := by
      rw [integral_const_mul,integral_integral_swap hLInt]
    _ = _ := by
      have hInner (w : ℝ) : (∫ p in D, L (p,w)) =
          ∑ e : Fin 4, deformedShiftVarianceContourEdgeWeight e *
            ∫ x in edgeInterval e, L' e (w,x) := by
        let F (z : ℂ) := B w*K (z,chart (w,v))
        have hK' : DifferentiableOn ℂ (fun z => K (z,chart (w,v))) S := hK1 (hV w)
        have hF : DifferentiableOn ℂ F S := (differentiableOn_const (c:=B w)).mul hK'
        have hG := integral_deformedShiftVarianceContourRectangle_eq_edges hf hχ hab hrh hNonreal hF
        simpa only [L,L',A,T,uncurry,F,mul_assoc,chart] using hG
      simp_rw [hInner]
      rw [integral_finsetSum _ (fun e _ => (hL' e).integral_prod_left.const_mul _)]
      simp only [integral_const_mul,L',T,uncurry]
      rfl

end LevyProbe
