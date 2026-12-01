module

public import Gaussian.DeformedShiftVarianceContourAreaCombine

/-! The growing compact physical test allows both exact Green steps on
the full spatial domain before localizing the lower horizontals. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_compact_eq_primitive_horizontal
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hEH : ε ≤ H)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfa'' : deriv (deriv f) a=0)
    (hfb : f b=0) (hfb' : deriv f b=0) (hfb'' : deriv (deriv f) b=0)
    (hPlus : χ H=0) (hMinus : χ (-H)=0) (s q : Bool) :
    let D := deformedShiftVarianceContourStrip a b ε H s
    let D' := deformedShiftVarianceContourStrip a b ε H q
    let y := deformedShiftVarianceContourHeight ε s
    let y' := deformedShiftVarianceContourHeight ε q
    let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
      -(deformedShiftVarianceContourOrientation s*deformedShiftVarianceContourOrientation q)*
        ∫ w in Icc a b, ∫ x in Icc a b, helfferAlmostAnalytic f χ x y*
          helfferAlmostAnalytic (deriv f) χ w y'*
            deformedShiftVarianceContourPrimitive u t (z x y) (z w y') := by
  intro D D' y y' z
  let lo := if q then ε else -H
  let hi := if q then H else -ε
  have hD' : D' = Icc a b ×ˢ Icc lo hi := by
    cases q <;> simp [D',lo,hi,deformedShiftVarianceContourStrip]
  have hN (v : ℝ) (hv : v ∈ Icc lo hi) : v ≠ 0 := by
    cases q
    · exact ((show v ≤ -ε from hv.2).trans_lt (neg_neg_of_pos hε)).ne
    · exact (hε.trans_le (show ε ≤ v from hv.1)).ne'
  have hEndA (v : ℝ) : helfferDbarTwice f χ a v=0 := by simp [helfferDbarTwice,hfa,hfa',hfa'']
  have hEndB (v : ℝ) : helfferDbarTwice f χ b v=0 := by simp [helfferDbarTwice,hfb,hfb',hfb'']
  have hEnd (z : ℂ) : deformedShiftVarianceContourEndpoint u t f χ a b lo hi z=0 := by
    simp [deformedShiftVarianceContourEndpoint,hEndA,hEndB]
  have hArea :
      deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
        -deformedShiftVarianceContourAreaPair f (deriv f) χ D D'
          (deformedShiftVarianceContourPrimitive u t) := by
    rw [hD',deformedShiftVarianceContourAreaPair_actual_eq_endpoint_sub hn u ht hf hχ hab hε hN s]
    simp_rw [hEnd,zero_sub,mul_neg,integral_neg,deformedShiftVarianceContourAreaPair_eq_nested]
    rfl
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hg : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hGreen := integral_integral_deformedShiftVarianceContourStrip_eq_nearHorizontals hf₂ hg hχ
    hab hε hEH hfa hfa' hfb hfb' hfa' hfa'' hfb' hfb'' hPlus hMinus
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1 s q
  rw [hArea,deformedShiftVarianceContourAreaPair,hGreen,neg_mul]

end LevyProbe
