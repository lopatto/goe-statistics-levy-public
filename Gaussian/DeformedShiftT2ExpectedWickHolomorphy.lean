module

public import Gaussian.DeformedShiftT2ExpectedWick
public import Gaussian.DeformedShiftT2JointHolomorphy
public import Gaussian.DeformedShiftVarianceContourAnalytic
import Gaussian.GOEConditioning

/-! The filled expected Wick kernel and its free reference are jointly
holomorphic on the same stable spectral domain. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem isOpen_nonreal_spectral_product :
    IsOpen {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0} := by
  have h : IsOpen {q : ℂ | q.im ≠ 0} := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  exact h.prod h

/-- The divided difference and its filled derivative are valid jointly
on the two spectral half-planes in every combination of signs. -/
theorem differentiableOn_deformedShiftFreeDividedDifference_deriv_second
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deriv (deformedShiftFreeDividedDifference u t p.1) p.2)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0} := by
  exact (analyticOnNhd_deriv_prod_second isOpen_nonreal_spectral_product
    (analyticOnNhd_deformedShiftFreeDividedDifference hn u ht)).differentiableOn

/-- The ensemble-mean filled Wick approximation is jointly
holomorphic wherever its actual outer stability is nonzero. -/
theorem differentiableOn_deformedShiftT2ExpectedWick
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (s : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2ExpectedWick u t f s p.1 p.2)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let T := {z : ℂ | z.im ≠ 0}
  let U := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0}
  let S := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0}
  have hSU : S ⊆ U := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hFirst : MapsTo (Prod.fst : ℂ × ℂ → ℂ) S T := fun _ hp => hp.1
  have hSecond : MapsTo (Prod.snd : ℂ × ℂ → ℂ) S T := fun _ hp => hp.2.1
  let D (p : ℂ × ℂ) := deformedShiftFreeDividedDifference u t p.1 p.2
  let D' (p : ℂ × ℂ) := deriv (deformedShiftFreeDividedDifference u t p.1) p.2
  have hD : DifferentiableOn ℂ D S :=
    (differentiableOn_deformedShiftFreeDividedDifference hn u ht).mono hSU
  have hD' : DifferentiableOn ℂ D' S :=
    (differentiableOn_deformedShiftFreeDividedDifference_deriv_second hn u ht).mono hSU
  have hQ : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftExpectedSchurResponse u t p.1) S :=
    (differentiableOn_deformedShiftExpectedSchurResponse u hu ht.le).comp differentiableOn_fst hFirst
  have hQi : DifferentiableOn ℂ (fun p : ℂ × ℂ => (1-deformedShiftExpectedSchurResponse u t p.1)⁻¹) S :=
    ((differentiableOn_const _).sub hQ).inv (fun p (hp : p ∈ S) => hp.2.2)
  have h₁ := (hD'.const_mul (2*(t : ℂ)^2)).neg
  have h₂ := (hD.const_mul (2*(t : ℂ)^2)).add_const (2*(t : ℂ))
  unfold deformedShiftT2ExpectedWick
  dsimp only
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.fun_sum
  intro i _
  let A := deformedShiftMeanSchurDenominator u i t
  let B (q : ℂ) := ∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ
  have hA : DifferentiableOn ℂ A T := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht.le
  have hA₀ (z : ℂ) (hz : z ∈ T) : A z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr hz).trans_le
    (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz))
  have hAz := (hA.comp differentiableOn_fst hFirst).inv (fun p (hp : p ∈ S) => hA₀ p.1 hp.1)
  have hAq := (hA.comp differentiableOn_snd hSecond).inv (fun p (hp : p ∈ S) => hA₀ p.2 hp.2.1)
  have hB : DifferentiableOn ℂ B T := by
    simpa only [one_mul] using differentiableOn_integral_mul_deformedShiftSchurTraceResponse u hu i ht.le
      (W := fun _ => 1) measurable_const (memLp_const (μ := μ) (1:ℂ))
  have hBq : DifferentiableOn ℂ (fun p : ℂ × ℂ => 1+B p.2) S :=
    (differentiableOn_const _).add (hB.comp differentiableOn_snd hSecond)
  simp only [div_eq_mul_inv]
  refine DifferentiableOn.fun_mul ?_ (differentiableOn_const _)
  exact ((hAz.pow 2).mul hQi).mul ((hAq.mul h₁).add (((hAq.pow 2).mul hBq).mul h₂))

/-- The signed actual Wick replacement with the analytic value at the
equal spectral argument restored. -/
def deformedShiftT2WickRemainderFilled {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) : ℂ :=
  (∑ i, deformedShiftT2LinearDeletion u t i (deformedShiftT2OuterWeight u t f i s z) q/
    (deformedShiftMeanSchurDenominator u i t z)^2)/
    (1-deformedShiftExpectedSchurResponse u t z)-deformedShiftT2ExpectedWick u t f s z q

/-- The filled stochastic Wick remainder is jointly holomorphic in
the same native domain as the actual contraction and its approximation. -/
theorem differentiableOn_deformedShiftT2WickRemainderFilled
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2WickRemainderFilled u t f s p.1 p.2)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0} := by
  let T := {z : ℂ | z.im ≠ 0}
  let U := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0}
  let S := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0}
  have hSU : S ⊆ U := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hFirst : MapsTo (Prod.fst : ℂ × ℂ → ℂ) S T := fun _ hp => hp.1
  have hQ : DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftExpectedSchurResponse u t p.1) S :=
    (differentiableOn_deformedShiftExpectedSchurResponse u hu ht.le).comp differentiableOn_fst hFirst
  have hQi : DifferentiableOn ℂ (fun p : ℂ × ℂ => (1-deformedShiftExpectedSchurResponse u t p.1)⁻¹) S :=
    ((differentiableOn_const _).sub hQ).inv (fun p (hp : p ∈ S) => hp.2.2)
  have hSite (i : Fin n) : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
      deformedShiftT2LinearDeletion u t i (deformedShiftT2OuterWeight u t f i s p.1) p.2/
      (deformedShiftMeanSchurDenominator u i t p.1)^2) S := by
    have hA := ((differentiableOn_deformedShiftMeanSchurDenominator u hu i ht.le).comp differentiableOn_fst hFirst).pow 2
    have hAi := hA.inv (fun p (hp : p ∈ S) => pow_ne_zero _
      (norm_pos_iff.mp ((abs_pos.mpr hp.1).trans_le (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hp.1))))
    have hL := (differentiableOn_deformedShiftT2SiteCovariance u hu i ht.le hf s).2.mono hSU
    simp only [div_eq_mul_inv]
    exact hL.mul hAi
  have hSum := DifferentiableOn.fun_sum (u := Finset.univ) (fun i _ => hSite i)
  simp only [deformedShiftT2WickRemainderFilled,div_eq_mul_inv]
  exact (hSum.mul hQi).sub (differentiableOn_deformedShiftT2ExpectedWick hn u hu ht f s)

end LevyProbe
