module

public import Gaussian.DeformedShiftVarianceContourAreaCombine

/-! The variance double integral of `-I₁,₁ + I₁,₂ + I₁,₃` is a weighted primitive, a
pure product trace and the two exact vertical endpoint contributions. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ContDiff

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_decompose
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ} (hab : a ≤ b)
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    let P := deformedShiftVarianceContourPrimitive u t
    let P₁ := deformedShiftVarianceContourWeightedPrimitive u t
    let B (z w : ℂ) := deformedShiftSubordinateProductTrace u t w z
    let E (e : ℝ) := deformedShiftVarianceContourAreaEndpoint f f χ D e r' h' P
    let E' (e : ℝ) := deformedShiftVarianceContourAreaEndpoint (deriv f) f χ D' e r h B
    deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
      E b-E a-deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P₁-
        (t:ℂ)*(E' b-E' a-deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D B) := by
  intro D D' P P₁ B E E'
  let S := {z : ℂ | z.im ≠ 0}
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let A := uncurry (helfferDbarTwice f χ)
  let B₀ := deformedShiftSubordinateProductTrace u t
  let A' := uncurry (helfferDbarTwice (deriv f) χ)
  let L (z w : ℂ) := deriv (fun v => B₀ v w) z
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hB₀ : AnalyticOnNhd ℂ (uncurry B₀) (S ×ˢ S) :=
    analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  have hL : ContinuousOn (uncurry L) (S ×ˢ S) :=
    (analyticOnNhd_deriv_prod_first (hS.prod hS) hB₀).continuousOn
  have hB : ContinuousOn (uncurry B) (S ×ˢ S) := by
    have hComp : ContinuousOn (uncurry B₀ ∘ Prod.swap) (S ×ˢ S) :=
      hB₀.continuousOn.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2,hp.1⟩)
    exact hComp
  have hP : ContinuousOn (uncurry P) (S ×ˢ S) :=
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1.continuousOn
  have hP₁ : ContinuousOn (uncurry P₁) (S ×ˢ S) :=
    (differentiableOn_deformedShiftVarianceContourWeightedPrimitive hn u ht).continuousOn
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hFirst :
      deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
        E b-E a-deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P := by
    calc
      _ = ∫ p in D, A p*
          (deformedShiftVarianceContourEndpoint u t f χ a b r' h' (z p) -
            ∫ q in D', A' q*P (z p) (z q)) := by
        rw [deformedShiftVarianceContourAreaPair_eq_nested]
        apply setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc.prod measurableSet_Icc)
        intro p hp
        have hN₀ : (z p).im ≠ 0 := by simpa [z,Complex.mul_im] using hN p.2 hp.2
        exact congrArg (A p * ·)
          (integral_helfferDbarTwice_mul_deformedShiftVarianceContourActual_rectangle
            hn u ht hf hχ hab hN' hN₀)
      _ = _ := integral_deformedShiftVarianceContourAreaEndpoint_sub_sub_eq hf₂ hf₂ hf' hχ hN hN' hP hP
  have hEq : P = fun z w => P₁ z w+(t:ℂ)*L z w := by
    funext z w
    have h := deformedShiftVarianceContourWeightedPrimitive_eq_sub u t z w
    change P₁ z w = P z w-(t:ℂ)*L z w at h
    rw [h]
    ring
  have hSecond : deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P =
      deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P₁+
        (t:ℂ)*deformedShiftVarianceContourAreaPair f (deriv f) χ D D' L := by
    rw [hEq]
    exact deformedShiftVarianceContourAreaPair_add_scaled hf₂ hf' hχ hN hN' hP₁ hL (t:ℂ)
  have hThird : deformedShiftVarianceContourAreaPair f (deriv f) χ D D' L =
      E' b-E' a-deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D B := by
    calc
      _ = ∫ q in D', A' q*((∫ y in Icc r h,
          helfferDbarTwice f χ b y*B (z q) ((b:ℂ)+(y:ℂ)*Complex.I) -
          helfferDbarTwice f χ a y*B (z q) ((a:ℂ)+(y:ℂ)*Complex.I))-
          ∫ p in D, A' p*B (z q) (z p)) :=
        deformedShiftVarianceContourAreaPair_deriv_productTrace_eq_endpoint_sub hn u ht
          hf hf' hχ hab hN hN'
      _ = _ := integral_deformedShiftVarianceContourAreaEndpoint_sub_sub_eq hf' hf₂ hf' hχ hN' hN hB hB
  rw [hFirst,hSecond,hThird]
  ring

end LevyProbe
