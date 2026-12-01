module

public import Gaussian.ShiftHelfferGreen

/-! Keep the vertical sides as exact one-dimensional terms before
estimating the finite endpoints in LSY (6.144)–(6.150). -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

/-- Rectangle boundary coordinates, ordered as right, left, top and bottom. -/
def deformedShiftVarianceContourEdge (a b r H : ℝ) (e : Fin 4) (x : ℝ) : ℝ × ℝ :=
  match e.val with
  | 0 => (b,x)
  | 1 => (a,x)
  | 2 => (x,H)
  | _ => (x,r)

def deformedShiftVarianceContourEdgeInterval (a b r H : ℝ) (e : Fin 4) : Set ℝ :=
  if e.val < 2 then Icc r H else Icc a b

/-- Exact outward weights for twice the complex divergence. -/
def deformedShiftVarianceContourEdgeWeight (e : Fin 4) : ℂ :=
  match e.val with
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | _ => -Complex.I

theorem continuous_deformedShiftVarianceContourEdge (a b r H : ℝ) (e : Fin 4) :
    Continuous (deformedShiftVarianceContourEdge a b r H e) := by
  fin_cases e
  · exact continuous_const.prodMk continuous_id
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.prodMk continuous_const
  · exact continuous_id.prodMk continuous_const

theorem mem_rectangle_deformedShiftVarianceContourEdge {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (e : Fin 4) {x : ℝ} (hx : x ∈ deformedShiftVarianceContourEdgeInterval a b r H e) :
    deformedShiftVarianceContourEdge a b r H e x ∈ Icc a b ×ˢ Icc r H := by
  fin_cases e
  · exact ⟨right_mem_Icc.mpr hab,hx⟩
  · exact ⟨left_mem_Icc.mpr hab,hx⟩
  · exact ⟨hx,right_mem_Icc.mpr hrH⟩
  · exact ⟨hx,left_mem_Icc.mpr hrH⟩

theorem isCompact_deformedShiftVarianceContourEdgeInterval (a b r H : ℝ) (e : Fin 4) :
    IsCompact (deformedShiftVarianceContourEdgeInterval a b r H e) := by
  unfold deformedShiftVarianceContourEdgeInterval
  split_ifs <;> exact isCompact_Icc

theorem measurableSet_deformedShiftVarianceContourEdgeInterval (a b r H : ℝ) (e : Fin 4) :
    MeasurableSet (deformedShiftVarianceContourEdgeInterval a b r H e) :=
  (isCompact_deformedShiftVarianceContourEdgeInterval a b r H e).measurableSet

theorem continuous_uncurry_helfferAlmostAnalytic {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hχ : Continuous χ) :
    Continuous (uncurry (helfferAlmostAnalytic f χ)) := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have := hf.continuous
  have := h1.continuous
  unfold uncurry helfferAlmostAnalytic
  fun_prop

/-- General rectangle Green formula in signed-edge form. Unlike the
compact horizontal variant it retains both vertical terms. -/
theorem integral_deformedShiftVarianceContourRectangle_eq_edges
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r H : ℝ} (hab : a ≤ b) (hrH : r ≤ H)
    (hNonreal : ∀ y ∈ Icc r H, y ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let T (p : ℝ × ℝ) := helfferAlmostAnalytic f χ p.1 p.2*F (chart p)
    (∫ p in Icc a b ×ˢ Icc r H, helfferDbarTwice f χ p.1 p.2*F (chart p)) =
      ∑ e : Fin 4, deformedShiftVarianceContourEdgeWeight e *
        ∫ x in deformedShiftVarianceContourEdgeInterval a b r H e,
          T (deformedShiftVarianceContourEdge a b r H e x) := by
  intro chart T
  let R := Icc a b ×ˢ Icc r H
  have hc : Continuous chart := by unfold chart; fun_prop
  have hT : ContinuousOn T R :=
    (continuous_uncurry_helfferAlmostAnalytic hf hχ.continuous).continuousOn.mul
      (hF.continuousOn.comp hc.continuousOn (fun p hp => by
        simpa [chart,Complex.mul_im] using hNonreal p.2 hp.2))
  have hI (e : Fin 4) : IntegrableOn (fun x => T (deformedShiftVarianceContourEdge a b r H e x))
      (deformedShiftVarianceContourEdgeInterval a b r H e) :=
    (hT.comp (continuous_deformedShiftVarianceContourEdge a b r H e).continuousOn
      (fun _ hx => mem_rectangle_deformedShiftVarianceContourEdge hab hrH e hx)).integrableOn_compact
        (isCompact_deformedShiftVarianceContourEdgeInterval a b r H e)
  have hG := integral_helfferDbarTwice_mul_holomorphic_eq_rectangle_boundary hf hχ hab hrH hNonreal hF
  change (∫ p in R, helfferDbarTwice f χ p.1 p.2*F (chart p)) =
    (∫ y in Icc r H, T (b,y)-T (a,y)) + Complex.I*(∫ x in Icc a b, T (x,H)-T (x,r)) at hG
  have hI₀ : IntegrableOn (fun y => T (b,y)) (Icc r H) := hI 0
  have hI₁ : IntegrableOn (fun y => T (a,y)) (Icc r H) := hI 1
  have hI₂ : IntegrableOn (fun x => T (x,H)) (Icc a b) := hI 2
  have hI₃ : IntegrableOn (fun x => T (x,r)) (Icc a b) := hI 3
  change (∫ p in R, helfferDbarTwice f χ p.1 p.2*F (chart p)) = _
  rw [hG,integral_sub hI₀ hI₁,integral_sub hI₂ hI₃]
  norm_num [Fin.sum_univ_four,deformedShiftVarianceContourEdgeWeight,
    deformedShiftVarianceContourEdgeInterval,deformedShiftVarianceContourEdge]
  ring

end LevyProbe
