module

public import Gaussian.DeformedShiftVarianceContourDecomposition
public import Gaussian.DeformedShiftVarianceContourMixedError

/-! The four oriented quadrants combine with the exact covariance scale
to produce the positive real Hilbert variance. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The actual real deterministic variance coefficient of the centered
characteristic equation in the finite deformed model. -/
def deformedShiftVarianceContourVariance {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f χ : ℝ → ℝ) (a b ε H : ℝ) : ℝ :=
  (1/(2*Real.pi^2))*(∑ s : Bool, ∑ q : Bool, deformedShiftVarianceContourAreaPair f f χ
    (deformedShiftVarianceContourStrip a b ε H s) (deformedShiftVarianceContourStrip a b ε H q)
    (deformedShiftVarianceContourActual u t)).re

/-- The simple physical pole surviving in a mixed quadrant. -/
def deformedShiftVarianceContourQuadrantPole (f g χ : ℝ → ℝ) (a b ε : ℝ)
    (s q : Bool) : ℂ :=
  if s=q then 0 else
    let v := deformedShiftVarianceContourHeight ε s
    let w := deformedShiftVarianceContourHeight ε q
    ∫ y in Icc a b, ∫ x in Icc a b, helfferAlmostAnalytic f χ x v*
      helfferAlmostAnalytic g χ y w*(((x-y:ℝ):ℂ)+((v-w:ℝ):ℂ)*Complex.I)⁻¹

theorem sum_deformedShiftVarianceContourQuadrantPole
    (f g χ : ℝ → ℝ) (a b ε : ℝ) :
    (∑ s : Bool, ∑ q : Bool, deformedShiftVarianceContourQuadrantPole f g χ a b ε s q) =
      deformedShiftVarianceContourMixedWeighted f g χ a b ε := by
  simp only [Fintype.sum_bool,deformedShiftVarianceContourQuadrantPole,
    deformedShiftVarianceContourHeight,ite_true,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,zero_add,add_zero,deformedShiftVarianceContourMixedWeighted]
  have h₁ : ε-(-ε)=2*ε := by ring
  have h₂ : -ε-ε= -(2*ε) := by ring
  simp only [h₁,h₂,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

theorem abs_deformedShiftVarianceContourVariance_sub_hilbert_le
    {n : ℕ} (u : UpperEntries n) (t : ℝ) {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {a b ε H T C M₀ M₁ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (hχ : χ ε=1) (hχ' : χ (-ε)=1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF : ∀ x ∈ Icc (-T) T, |f x| ≤ M₀) (hF' : ∀ x ∈ Icc (-T) T, |deriv f x| ≤ M₁)
    (hApprox : ∀ s q : Bool,
      ‖deformedShiftVarianceContourAreaPair f f χ
        (deformedShiftVarianceContourStrip a b ε H s)
        (deformedShiftVarianceContourStrip a b ε H q) (deformedShiftVarianceContourActual u t) -
        deformedShiftVarianceContourQuadrantPole f (deriv f) χ (-T) T ε s q‖ ≤ C) :
    let Q := deformedShiftVarianceContourHilbertKernel (2*ε)
    let L₁ := ∫ x in Icc (-T) T, |deriv f x|
    let L₂ := ∫ x in Icc (-T) T, |deriv (deriv f) x|
    |deformedShiftVarianceContourVariance u t f χ a b ε H-
      (1/Real.pi^2)*(∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*Q (x-y)))| ≤
      (1/(2*Real.pi^2))*(4*C+ε*L₁*L₂+(2*Real.pi*ε)*(M₁*L₁+M₀*L₂)) := by
  intro Q L₁ L₂
  let g := deriv f
  let A (s q : Bool) := deformedShiftVarianceContourAreaPair f f χ
    (deformedShiftVarianceContourStrip a b ε H s)
    (deformedShiftVarianceContourStrip a b ε H q) (deformedShiftVarianceContourActual u t)
  let P (s q : Bool) := deformedShiftVarianceContourQuadrantPole f g χ (-T) T ε s q
  let W := deformedShiftVarianceContourMixedWeighted f g χ (-T) T ε
  let R := deformedShiftVarianceContourMixedPhysical f g (-T) T ε
  have hSum : ‖(∑ s, ∑ q, A s q)-W‖ ≤ 4*C := by
    unfold W
    rw [← sum_deformedShiftVarianceContourQuadrantPole f g χ (-T) T ε]
    change ‖(∑ s, ∑ q, A s q)-(∑ s, ∑ q, P s q)‖ ≤ 4*C
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ s, ‖∑ q, (A s q-P s q)‖ := norm_sum_le _ _
      _ ≤ ∑ s : Bool, ∑ q : Bool, C := Finset.sum_le_sum fun s _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => hApprox s q)
      _ = _ := by
        simp
        ring
  have hReal : |(∑ s, ∑ q, A s q).re-W.re| ≤ 4*C := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hSum
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg : ContDiff ℝ 1 g := (contDiff_succ_iff_deriv.mp hf).2.2
  have hErr := abs_deformedShiftVarianceContourMixedWeighted_re_sub_le hf₁ hg (by linarith : -T ≤ T)
    hε hχ hχ' hM₀ hM₁ hF hF'
  have hNorm := deformedShiftVarianceContourMixedPhysical_real_normalization hf.continuous hg.continuous
    (-T) T hε
  change (1/(2*Real.pi^2))*R.re =
    (1/Real.pi^2)*(∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*Q (x-y))) at hNorm
  rw [← hNorm]
  change |(1/(2*Real.pi^2))*(∑ s, ∑ q, A s q).re-(1/(2*Real.pi^2))*R.re| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi^2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (abs_sub_le (∑ s, ∑ q, A s q).re W.re R.re).trans (add_le_add hReal hErr)
  exact h.trans_eq (by ring)

end LevyProbe
