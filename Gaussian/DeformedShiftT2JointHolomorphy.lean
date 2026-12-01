module

public import Gaussian.DeformedShiftT2DeletionKernel
public import Gaussian.DeformedShiftT2SampleEnvelope
public import Gaussian.ShiftTwoHeightHolomorphy
import Gaussian.DiagonalResolventComplex
import Gaussian.GOEConditioning
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The exact two-height T2 deletion error is jointly holomorphic
before either of its contour integrations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace LevyProbe

private theorem differentiableAt_deformedShiftSchurDenominator_sample {n : ℕ}
    (w : UpperEntries n) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (fun v : ℂ => deformedShiftSchurDenominator w i v.re v.im) z := by
  have h0 : diagonalResolventComplex w i z ≠ 0 := by
    intro h
    have h' : |z.im| ≤ ‖-(diagonalResolventComplex w i z)⁻¹‖ :=
      abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz
    rw [h, inv_zero, neg_zero, norm_zero] at h'
    exact (abs_pos.mpr hz).not_ge h'
  exact ((differentiableAt_diagonalResolventComplex w i hz).inv h0).neg

private theorem differentiableAt_deformedShiftSchurTraceResponse_sample {n : ℕ}
    (w : UpperEntries n) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (fun v : ℂ => deformedShiftSchurTraceResponse w i v.re v.im) z := by
  let J := {j : Fin n // j ≠ i}
  let G (v : ℂ) : Matrix J J ℂ := minorResolvent w i v.re v.im
  let r (j : J) : ℂ := (symmetricFill w j i : ℂ)
  let R (v : ℂ) := ∑ j : J, ∑ k : J, (r j*r k)*(G v*G v) j k
  have hG : DifferentiableAt ℂ G z := (hasDerivAt_minorResolvent_complex w i hz).differentiableAt
  have hRR : DifferentiableAt ℂ (fun v : ℂ => G v*G v) z := hG.fun_mul hG
  have hD : DifferentiableAt ℂ R z := by
    apply DifferentiableAt.fun_sum
    intro j _
    apply DifferentiableAt.fun_sum
    intro k _
    let L := (Matrix.entryLinearMap ℂ ℂ j k : Matrix J J ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    exact (L.differentiableAt.comp z hRR).const_mul _
  have hn : ∀ᶠ v : ℂ in 𝓝 z, v.im ≠ 0 :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl.mem_nhds hz
  refine hD.congr_of_eventuallyEq (hn.mono fun v hv => ?_)
  change deformedShiftSchurTraceResponse w i v.re v.im = R v
  rw [deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne w i v.re hv]
  simp only [R,realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum,G,r]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The true deletion and its signed linear approximation are jointly
holomorphic in the independent outer and inner spectral parameters. -/
theorem differentiableOn_deformedShiftT2SiteCovariance
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    let μ := gaussianFrom u t
    let S := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0}
    let W := deformedShiftT2OuterWeight u t f i s
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftComplexDeletionCovariance μ i (W p.1) p.2) S ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2LinearDeletion u t i (W p.1) p.2) S := by
  intro μ S W
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let T := {v : ℂ | v.im ≠ 0}
  have hT : IsOpen T := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hSecond : MapsTo (Prod.snd : ℂ × ℂ → ℂ) S T := fun _ hp => hp.2
  let a := deformedShiftMeanSchurDenominator u i t
  let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im-a z
  let B₀ (z : ℂ) (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
  let b (z : ℂ) := ∫ w, B₀ z w ∂μ
  let B (z : ℂ) (w : UpperEntries n) := B₀ z w-b z
  let D₀ (z : ℂ) := deformedShiftDeletionTrace i z
  let d (z : ℂ) := ∫ w, D₀ z w ∂μ
  let D (z : ℂ) (w : UpperEntries n) := D₀ z w-d z
  have haD : DifferentiableOn ℂ a T := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht
  have ha₀ (z : ℂ) (hz : z ∈ T) : a z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr hz).trans_le
    (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz))
  have hbD : DifferentiableOn ℂ b T := by
    simpa only [one_mul] using differentiableOn_integral_mul_deformedShiftSchurTraceResponse u hu i ht
      (W := fun _ => 1) measurable_const (memLp_const (μ := μ) (1:ℂ))
  have hdD : DifferentiableOn ℂ d T := by
    have h := differentiableOn_integral_mul_nonreal_of_integrable_weight (μ := μ)
      (W := fun _ => (1:ℂ)) measurable_const (integrable_const _)
      (F := D₀) (fun _ hz => measurable_deformedShiftDeletionTrace i hz)
      (fun w _ hz => differentiableAt_deformedShiftDeletionTrace w i hz) (by norm_num : 0 ≤ (2:ℝ))
      (fun w _ hz => norm_deformedShiftDeletionTrace_le i hz w)
    simpa only [one_mul] using h
  have hAm (z : ℂ) (hz : z.im ≠ 0) : Measurable (A z) :=
    (((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg).sub_const _
  have hBm (z : ℂ) (hz : z.im ≠ 0) : Measurable (B z) :=
    (measurable_deformedShiftSchurTraceResponse_of_ne i z.re hz).sub_const _
  have hDm (z : ℂ) (hz : z.im ≠ 0) : Measurable (D z) :=
    (measurable_deformedShiftDeletionTrace i hz).sub_const _
  have hAD (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun v => A v w) z :=
    (differentiableAt_deformedShiftSchurDenominator_sample w i hz).sub ((haD z hz).differentiableAt (hT.mem_nhds hz))
  have hBD (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun v => B v w) z :=
    (differentiableAt_deformedShiftSchurTraceResponse_sample w i hz).sub ((hbD z hz).differentiableAt (hT.mem_nhds hz))
  have hDD (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun v => D v w) z :=
    (differentiableAt_deformedShiftDeletionTrace w i hz).sub ((hdD z hz).differentiableAt (hT.mem_nhds hz))
  have hWm (z : ℂ) (hz : z.im ≠ 0) : Measurable (W z) :=
    (measurable_deformedShiftMinorPhase μ hf i s).mul (hAm z hz)
  have hWD (w : UpperEntries n) (z : ℂ) (hz : z.im ≠ 0) :
      DifferentiableAt ℂ (fun v => W v w) z := (hAD w z hz).const_mul _
  have hWN (w : UpperEntries n) (z : ℂ) : ‖W z w‖ = ‖A z w‖ := by
    unfold W deformedShiftT2OuterWeight A
    rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]
  have hc (e : ℝ) (he : 0 < e) := exists_deformedShift_t2_sample_envelope u hu i ht he
  have hJoint (F : ℂ → UpperEntries n → ℂ)
      (hFm : ∀ z : ℂ, z.im ≠ 0 → Measurable (F z))
      (hFD : ∀ (w : UpperEntries n) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun v => F v w) z)
      (hFK : ∀ (z : ℂ) (w : UpperEntries n), ‖F z w‖ ≤ max ‖A z w‖ (max ‖B z w‖ ‖D z w‖)) :
      DifferentiableOn ℂ (fun p : ℂ × ℂ => ∫ w, W p.1 w*F p.2 w ∂μ) S := by
    refine differentiableOn_integral_mul_two_nonreal hWm hFm hWD hFD ?_
    intro e he
    obtain ⟨K,hK,hK₀,hCap⟩ := hc e he
    refine ⟨K,hK,hK₀,fun w z hz => ?_⟩
    obtain ⟨hA,hB,hD⟩ := hCap w z hz
    exact ⟨(hWN w z).trans_le hA,(hFK z w).trans (max_le hA (max_le hB hD))⟩
  have hJ₁ := hJoint D hDm hDD (fun _ _ => (le_max_right _ _).trans (le_max_right _ _))
  have hJ₂ := hJoint B hBm hBD (fun _ _ => (le_max_left _ _).trans (le_max_right _ _))
  have hJ₃ := hJoint A hAm hAD (fun _ _ => le_max_left _ _)
  have hA₂ : DifferentiableOn ℂ (fun p : ℂ × ℂ => a p.2) S := haD.comp differentiableOn_snd hSecond
  have hB₂ : DifferentiableOn ℂ (fun p : ℂ × ℂ => 1+b p.2) S :=
    (differentiableOn_const _).add (hbD.comp differentiableOn_snd hSecond)
  have hA₂inv := hA₂.inv (fun p (hp : p ∈ S) => ha₀ p.2 hp.2)
  have hA₂sqInv := (hA₂.pow 2).inv (fun p (hp : p ∈ S) => pow_ne_zero _ (ha₀ p.2 hp.2))
  exact ⟨hJ₁,(hJ₂.neg.mul hA₂inv).add ((hB₂.mul hA₂sqInv).mul hJ₃)⟩

/-- The actual residual from the two Wick expansions is jointly
holomorphic at every pair of nonreal heights where its outer
expected loop denominator is stable. -/
theorem differentiableOn_deformedShiftT2DeletionKernel
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftT2DeletionKernel u t f s p.1 p.2)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0} := by
  let T := {v : ℂ | v.im ≠ 0}
  let U := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0}
  let S := {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0}
  let Q := deformedShiftExpectedSchurResponse u t
  have hSU : S ⊆ U := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hFirst : MapsTo (Prod.fst : ℂ × ℂ → ℂ) S T := fun _ hp => hp.1
  have hQ : DifferentiableOn ℂ (fun p : ℂ × ℂ => Q p.1) S :=
    (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).comp differentiableOn_fst hFirst
  have hSt : DifferentiableOn ℂ (fun p : ℂ × ℂ => 1-Q p.1) S := (differentiableOn_const _).sub hQ
  unfold deformedShiftT2DeletionKernel
  simp only [div_eq_mul_inv]
  refine DifferentiableOn.fun_mul ?_ ?_
  swap
  · exact hSt.inv (fun p (hp : p ∈ S) => hp.2.2)
  apply DifferentiableOn.fun_sum
  intro i _
  have hA₁ := ((differentiableOn_deformedShiftMeanSchurDenominator u hu i ht).comp differentiableOn_fst hFirst).pow 2
  have hAinv := hA₁.inv (fun p (hp : p ∈ S) => pow_ne_zero _
    (norm_pos_iff.mp ((abs_pos.mpr hp.1).trans_le (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hp.1))))
  obtain ⟨hD,hL⟩ := differentiableOn_deformedShiftT2SiteCovariance u hu i ht hf s
  exact ((hD.mono hSU).sub (hL.mono hSU)).mul hAinv

end LevyProbe
