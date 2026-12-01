module

public import Gaussian.DeformedShiftWeightedVariance
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The removable diagonal extends the variance kernels to holomorphic
functions on each nonreal spectral rectangle. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The physical Stieltjes difference quotient with its true derivative
at equal nonreal arguments. -/
def deformedShiftFreeDividedDifference {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z v : ℂ) : ℂ :=
  dslope (deformedFreeStieltjesComplex u t) z v

theorem deformedShiftFreeDividedDifference_of_ne {n : ℕ} (u : UpperEntries n) (t : ℝ)
    {z v : ℂ} (hne : z ≠ v) :
    deformedShiftFreeDividedDifference u t z v =
      (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v) := by
  rw [deformedShiftFreeDividedDifference,dslope_of_ne _ hne.symm,slope,smul_eq_mul,div_eq_mul_inv,vsub_eq_sub]
  rw [show v-z = -(z-v) by ring,
    show deformedFreeStieltjesComplex u t v-deformedFreeStieltjesComplex u t z =
      -(deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v) by ring,inv_neg]
  ring

theorem deformedShiftFreeDividedDifference_self {n : ℕ} (u : UpperEntries n) (t : ℝ) (z : ℂ) :
    deformedShiftFreeDividedDifference u t z z = deriv (deformedFreeStieltjesComplex u t) z :=
  dslope_same _ _

/-- The finite characteristic pole formula gives a jointly regular
quotient including the diagonal. In particular its denominator cannot
vanish anywhere in the nonreal product domain. -/
theorem deformedShiftFreeDividedDifference_eq_productTrace_div
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {z v : ℂ} (hz : z.im ≠ 0) (hv : v.im ≠ 0) :
    let B := deformedShiftSubordinateProductTrace u t z v
    1-(t : ℂ)*B ≠ 0 ∧ deformedShiftFreeDividedDifference u t z v = B/(1-(t : ℂ)*B) := by
  intro B
  let D := deformedShiftFreeDividedDifference u t z v
  have h := show D*(1-(t : ℂ)*B) = B by
    by_cases he : z = v
    · subst v
      have hB : deformedShiftSubordinateProductTrace u t z z = deformedShiftSubordinatePoleSquareMean u t z := by
        simp only [deformedShiftSubordinateProductTrace,deformedShiftSubordinatePoleSquareMean,pow_two]
      dsimp only [B,D]
      rw [hB,deformedShiftFreeDividedDifference_self]
      have hStab := deformedShiftSubordination_stability_mul_response hn u ht hz
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      apply mul_left_cancel₀ htC
      linear_combination hStab
    · have h := deformedShiftSubordinateProductTrace_mul_one_add_dividedDifference hn u ht.le hz hv he
      change B*(1+(t : ℂ)*((deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v))) =
        (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v) at h
      rw [← deformedShiftFreeDividedDifference_of_ne u t he] at h
      change B*(1+(t : ℂ)*D) = D at h
      linear_combination -h
  have hNonzero : 1-(t : ℂ)*B ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    simp [← h] at he
  exact ⟨hNonzero,(eq_div_iff hNonzero).2 h⟩

/-- The characteristic pole trace is holomorphic jointly in its two
nonreal arguments. -/
theorem differentiableOn_deformedShiftSubordinateProductTrace
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftSubordinateProductTrace u t p.1 p.2) (S ×ˢ S) := by
  intro S
  have hG (j : Fin n) : DifferentiableOn ℂ (fun z => deformedShiftSubordinatePole u t z j) S :=
    fun _ hz => (hasDerivAt_deformedShiftSubordinatePole hn u ht hz j).differentiableAt.differentiableWithinAt
  have h₁ (j : Fin n) : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftSubordinatePole u t p.1 j) (S ×ˢ S) :=
    (hG j).comp differentiableOn_fst (fun _ hp => hp.1)
  have h₂ (j : Fin n) : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftSubordinatePole u t p.2 j) (S ×ˢ S) :=
    (hG j).comp differentiableOn_snd (fun _ hp => hp.2)
  unfold deformedShiftSubordinateProductTrace
  exact (DifferentiableOn.fun_sum fun j (_ : j ∈ Finset.univ) => (h₁ j).mul (h₂ j)).const_mul _

/-- The filled Stieltjes quotient is jointly holomorphic, so the same-sign
double contour integrals retain their legitimate diagonal values. -/
theorem differentiableOn_deformedShiftFreeDividedDifference
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftFreeDividedDifference u t p.1 p.2) (S ×ˢ S) := by
  intro S
  let B (p : ℂ × ℂ) := deformedShiftSubordinateProductTrace u t p.1 p.2
  have hB : DifferentiableOn ℂ B (S ×ˢ S) := differentiableOn_deformedShiftSubordinateProductTrace hn u ht
  have hS : DifferentiableOn ℂ (fun p => 1-(t : ℂ)*B p) (S ×ˢ S) :=
    (differentiableOn_const (c := (1 : ℂ))).sub (hB.const_mul (t : ℂ))
  have h := hB.mul (hS.inv (fun p (hp : p ∈ S ×ˢ S) =>
    (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hp.1 hp.2).1))
  apply h.congr
  intro p hp
  simpa only [B,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hp.1 hp.2).2

end LevyProbe
