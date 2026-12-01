module

public import Gaussian.DeformedShiftVarianceContourGreen
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Two exact complex Green steps on the product of signed variance strips. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

private theorem continuous_helfferDbarTwice_uncurry {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) :
    Continuous (uncurry (helfferDbarTwice f χ)) := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) (deriv f) from h1)).2.2.continuous
  have hχ1 : Continuous (deriv χ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) χ from hχ)).2.2.continuous
  have := hf.continuous
  have := h1.continuous
  have := hχ.continuous
  unfold uncurry helfferDbarTwice
  fun_prop

private theorem continuous_helfferAlmostAnalytic_horizontal {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (η : ℝ) :
    Continuous (fun x => helfferAlmostAnalytic f χ x η) := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have := hf.continuous
  have := h1.continuous
  unfold helfferAlmostAnalytic
  fun_prop

theorem isCompact_deformedShiftVarianceContourStrip (a b ε H : ℝ) (s : Bool) :
    IsCompact (deformedShiftVarianceContourStrip a b ε H s) := by
  cases s <;> exact isCompact_Icc.prod isCompact_Icc

private theorem im_ne_zero_of_mem_deformedShiftVarianceContourStrip
    {a b ε H : ℝ} (hε : 0 < ε) {s : Bool} {p : ℝ × ℝ}
    (hp : p ∈ deformedShiftVarianceContourStrip a b ε H s) :
    ((p.1:ℂ)+(p.2:ℂ)*Complex.I).im ≠ 0 := by
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    mul_one,zero_mul,add_zero,zero_add]
  cases s
  · have h : p.2 ≤ -ε := hp.2.2
    exact (h.trans_lt (neg_neg_of_pos hε)).ne
  · have h : ε ≤ p.2 := hp.2.1
    exact (hε.trans_le h).ne'

/-- With compact horizontal support and vanishing outer cutoff, two
area integrals against a jointly holomorphic kernel become one of the
four exact signed horizontal integrals. -/
theorem integral_integral_deformedShiftVarianceContourStrip_eq_nearHorizontals
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hEH : ε ≤ H)
    (hfa : f a = 0) (hfa' : deriv f a = 0) (hfb : f b = 0) (hfb' : deriv f b = 0)
    (hga : g a = 0) (hga' : deriv g a = 0) (hgb : g b = 0) (hgb' : deriv g b = 0)
    (hPlus : χ H = 0) (hMinus : χ (-H) = 0)
    {K : ℂ × ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; DifferentiableOn ℂ K (S ×ˢ S)) (s q : Bool) :
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let y := deformedShiftVarianceContourHeight ε s
    let v := deformedShiftVarianceContourHeight ε q
    (∫ p in deformedShiftVarianceContourStrip a b ε H s,
      ∫ p' in deformedShiftVarianceContourStrip a b ε H q,
        helfferDbarTwice f χ p.1 p.2 * helfferDbarTwice g χ p'.1 p'.2 * K (chart p,chart p')) =
      deformedShiftVarianceContourOrientation s * deformedShiftVarianceContourOrientation q *
        ∫ w in Icc a b, ∫ x in Icc a b, helfferAlmostAnalytic f χ x y *
          helfferAlmostAnalytic g χ w v * K (chart (x,y),chart (w,v)) := by
  intro chart y v
  let S : Set ℂ := {z | z.im ≠ 0}
  let D := deformedShiftVarianceContourStrip a b ε H s
  let D' := deformedShiftVarianceContourStrip a b ε H q
  let A := uncurry (helfferDbarTwice f χ)
  let B (w : ℝ) := helfferAlmostAnalytic g χ w v
  let c := deformedShiftVarianceContourOrientation s
  let c' := deformedShiftVarianceContourOrientation q
  have hp (p : ℝ × ℝ) (hp : p ∈ D) : chart p ∈ S :=
    im_ne_zero_of_mem_deformedShiftVarianceContourStrip hε hp
  have hV (w : ℝ) : chart (w,v) ∈ S := by
    have hv : v ≠ 0 := by cases q <;> simp [v,deformedShiftVarianceContourHeight,hε.ne']
    simpa [chart,S,Complex.mul_im] using hv
  have hK2 {z : ℂ} (hz : z ∈ S) : DifferentiableOn ℂ (fun w => K (z,w)) S :=
    hK.comp ((differentiableOn_const (c:=z) (s:=S)).prodMk differentiableOn_id)
      (fun _ hw => ⟨hz,hw⟩)
  have hK1 {w : ℂ} (hw : w ∈ S) : DifferentiableOn ℂ (fun z => K (z,w)) S :=
    hK.comp (differentiableOn_id.prodMk (differentiableOn_const (c:=w) (s:=S)))
      (fun _ hz => ⟨hz,hw⟩)
  have hChart : Continuous chart := by unfold chart; fun_prop
  let L (x : (ℝ × ℝ) × ℝ) := A x.1 * B x.2 * K (chart x.1,chart (x.2,v))
  have hL : ContinuousOn L (D ×ˢ Icc a b) := by
    have hA : Continuous A := continuous_helfferDbarTwice_uncurry hf hχ
    have hB : Continuous B := continuous_helfferAlmostAnalytic_horizontal hg v
    have hC : Continuous (fun x : (ℝ × ℝ) × ℝ => (chart x.1,chart (x.2,v))) :=
      (hChart.comp continuous_fst).prodMk (hChart.comp (continuous_snd.prodMk continuous_const))
    exact (((hA.comp continuous_fst).mul (hB.comp continuous_snd)).continuousOn).mul
      (hK.continuousOn.comp hC.continuousOn (fun x hx => ⟨hp x.1 hx.1,hV x.2⟩))
  have hD : MeasurableSet D := by cases s <;> exact measurableSet_Icc.prod measurableSet_Icc
  have hLInt : Integrable L ((volume.restrict D).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hL.integrableOn_compact
      ((isCompact_deformedShiftVarianceContourStrip a b ε H s).prod isCompact_Icc)
  calc
    _ = ∫ p in D, c'*(∫ w in Icc a b, L (p,w)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD] with p hp'
      simp_rw [mul_assoc]
      rw [integral_const_mul,
        integral_deformedShiftVarianceContourStrip_eq_nearHorizontal hg hχ hab hε hEH
          hga hga' hgb hgb' hPlus hMinus (hK2 (hp p hp')) q]
      change A p*(c'*(∫ w in Icc a b, B w*K (chart p,chart (w,v)))) = _
      rw [← mul_assoc,mul_comm (A p) c',mul_assoc,← integral_const_mul]
      simp only [L,mul_assoc]
    _ = c'*(∫ w in Icc a b, ∫ p in D, L (p,w)) := by
      rw [integral_const_mul,integral_integral_swap hLInt]
    _ = _ := by
      have hInner (w : ℝ) : (∫ p in D, L (p,w)) =
          c*(∫ x in Icc a b, helfferAlmostAnalytic f χ x y*B w*K (chart (x,y),chart (w,v))) := by
        have hG := integral_deformedShiftVarianceContourStrip_eq_nearHorizontal hf hχ hab hε hEH
          hfa hfa' hfb hfb' hPlus hMinus (hK1 (hV w)) s
        change (∫ p in D, A p*K (chart p,chart (w,v))) =
          c*(∫ x in Icc a b, helfferAlmostAnalytic f χ x y*K (chart (x,y),chart (w,v))) at hG
        simp only [L]
        simp_rw [mul_right_comm _ (B w)]
        rw [integral_mul_const,hG,integral_mul_const]
        ring
      simp_rw [hInner,integral_const_mul]
      ring

end LevyProbe
