module

public import Gaussian.ShiftHelfferGreen

/-! The signed lower-height boundary of either nonreal variance rectangle. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The nonreal half of the contour with the specified height sign. -/
def deformedShiftVarianceContourStrip (a b ε H : ℝ) (positive : Bool) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ (if positive then Icc ε H else Icc (-H) (-ε))

/-- The interior horizontal line closest to the real axis. -/
def deformedShiftVarianceContourHeight (ε : ℝ) (positive : Bool) : ℝ :=
  if positive then ε else -ε

/-- The exact factor from Green's theorem for twice the Wirtinger derivative. -/
def deformedShiftVarianceContourOrientation (positive : Bool) : ℂ :=
  if positive then -Complex.I else Complex.I

/-- Two actual area-to-line factors have opposite sign for matching
height signs and matching sign for opposite heights. -/
theorem deformedShiftVarianceContourOrientation_mul (s q : Bool) :
    deformedShiftVarianceContourOrientation s * deformedShiftVarianceContourOrientation q =
      if s = q then -1 else 1 := by
  cases s <;> cases q <;> simp [deformedShiftVarianceContourOrientation,Complex.I_mul_I]

/-- If the test and its first derivative vanish at the finite horizontal
endpoints and the far height cutoff is zero, the only boundary is the
signed lower-height horizontal. -/
theorem integral_deformedShiftVarianceContourStrip_eq_nearHorizontal
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hEH : ε ≤ H)
    (ha : f a = 0) (ha' : deriv f a = 0) (hb : f b = 0) (hb' : deriv f b = 0)
    (hPlus : χ H = 0) (hMinus : χ (-H) = 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    (positive : Bool) :
    let y := deformedShiftVarianceContourHeight ε positive
    (∫ p in deformedShiftVarianceContourStrip a b ε H positive,
      helfferDbarTwice f χ p.1 p.2 * F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) =
      deformedShiftVarianceContourOrientation positive *
        ∫ x in Icc a b, helfferAlmostAnalytic f χ x y * F ((x:ℂ)+(y:ℂ)*Complex.I) := by
  intro y
  have hA (c : ℝ) : helfferAlmostAnalytic f χ a c = 0 := by
    simp [helfferAlmostAnalytic,ha,ha']
  have hB (c : ℝ) : helfferAlmostAnalytic f χ b c = 0 := by
    simp [helfferAlmostAnalytic,hb,hb']
  cases positive with
  | false =>
    have hy : ∀ y ∈ Icc (-H) (-ε), y ≠ 0 := fun _ h => ne_of_lt (h.2.trans_lt (neg_neg_of_pos hε))
    have hG := integral_helfferDbarTwice_mul_holomorphic_eq_rectangle_boundary hf hχ hab
      (neg_le_neg hEH) hy hF
    simp only [deformedShiftVarianceContourStrip,deformedShiftVarianceContourOrientation,
      deformedShiftVarianceContourHeight,y,Bool.false_eq_true,ite_false]
    dsimp only at hG
    simpa only [hA,hB,zero_mul,sub_self,integral_zero,zero_add,
      show ∀ x, helfferAlmostAnalytic f χ x (-H) = 0 by intro x; simp [helfferAlmostAnalytic,hMinus],
      sub_zero] using hG
  | true =>
    have hy : ∀ y ∈ Icc ε H, y ≠ 0 := fun _ h => ne_of_gt (hε.trans_le h.1)
    have hG := integral_helfferDbarTwice_mul_holomorphic_eq_rectangle_boundary hf hχ hab hEH hy hF
    simp only [deformedShiftVarianceContourStrip,deformedShiftVarianceContourOrientation,
      deformedShiftVarianceContourHeight,y,ite_true]
    dsimp only at hG
    simp only [hA,hB,zero_mul,sub_self,integral_zero,zero_add,
      show ∀ x, helfferAlmostAnalytic f χ x H = 0 by intro x; simp [helfferAlmostAnalytic,hPlus],
      zero_sub,integral_neg,mul_neg] at hG
    simpa only [neg_mul] using hG

end LevyProbe
