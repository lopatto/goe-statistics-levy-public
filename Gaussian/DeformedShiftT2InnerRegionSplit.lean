module

public import Gaussian.DeformedShiftT2InnerOutgoing
public import Gaussian.DeformedShiftT2PhaseFullArea
public import Gaussian.DeformedShiftT2NearAxisSolved
import Gaussian.GOEConditioning

/-! The actual full inner T2 phase area decomposes exactly into the
real-axis, retained central, and retained outgoing integrals. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

theorem setIntegral_abs_height_lt_eq_le (h : ℝ) (F : ℝ × ℝ → ℂ) :
    (∫ p in {q : ℝ × ℝ | |q.2| < h}, F p) = ∫ p in {q : ℝ × ℝ | |q.2| ≤ h}, F p := by
  apply setIntegral_congr_set
  filter_upwards [ae_spectral_height_ne h,ae_spectral_height_ne (-h)] with p hp hnp
  refine ⟨le_of_lt,fun hp' => lt_of_le_of_ne hp' ?_⟩
  intro he
  rcases le_or_gt 0 p.2 with hy | hy
  · rw [abs_of_nonneg hy] at he
    exact hp he
  · rw [abs_of_neg hy] at he
    apply hnp
    linarith only [he]

theorem integral_eq_near_add_central_add_outgoing
    {G : ℝ × ℝ → ℂ} (hI : Integrable G) (q ε h : ℝ) :
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    let D := deformedShiftVarianceContourCentralRegion q ε h
    (∫ p, G p) = (∫ p in deformedShiftT2NearAxis ε,G p)+(∫ p in D,G p)+(∫ p in S \ D,G p) := by
  intro S D
  let A : Set (ℝ × ℝ) := {p | |p.2| < ε}
  have hAbs : Measurable (fun p : ℝ × ℝ => |p.2|) := continuous_abs.measurable.comp measurable_snd
  have hS : MeasurableSet S := measurableSet_le measurable_const hAbs
  have hD : MeasurableSet D := (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le measurable_const hAbs).inter (measurableSet_le hAbs measurable_const))
  have hSub : D ⊆ S := fun p hp => hp.2.1
  have hUniv : A ∪ S = univ := by
    ext p; simp [A,S,lt_or_ge |p.2| ε]
  have hDisj : Disjoint A S := disjoint_left.mpr fun p hA hS => (not_le_of_gt (show |p.2| < ε from hA)) hS
  have hRest : (∫ p in S, G p) = (∫ p in D,G p)+(∫ p in S \ D,G p) := by
    rw [setIntegral_sdiff hD hI.integrableOn hSub]
    ring
  calc
    _ = ∫ p in A ∪ S, G p := by rw [hUniv,Measure.restrict_univ]
    _ = (∫ p in A, G p)+(∫ p in S, G p) :=
      setIntegral_union hDisj hS hI.integrableOn hI.integrableOn
    _ = _ := by rw [setIntegral_abs_height_lt_eq_le,hRest]; simp only [deformedShiftT2NearAxis,add_assoc]

theorem integrable_helfferDbarTwice_mul_deletionCovariance
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0) :
    Integrable (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) := by
  let D : Set (ℝ × ℝ) := {p | p.2 ≠ 0}
  have hD : MeasurableSet D := (isOpen_ne_fun continuous_snd continuous_const).measurableSet
  have hI := integrableOn_helfferDbarTwice_mul_deletionCovariance i hW hWI hf hχ hfs hχs he hFlat hD
    (fun p hp => hp)
  have hEq : D =ᵐ[(volume : Measure (ℝ × ℝ))] univ := by
    filter_upwards [ae_spectral_height_ne 0] with p hp
    simp [D,hp]
  rwa [IntegrableOn,Measure.restrict_congr_set hEq,Measure.restrict_univ] at hI

set_option maxHeartbeats 700000 in
theorem deformedShiftT2SolvedFullArea_sub_central_eq_near_add_outgoing
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0)
    (q ε h s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let A := uncurry (helfferDbarTwice f χ)
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    let D := deformedShiftVarianceContourCentralRegion q ε h
    let c := ((s:ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))
    deformedShiftT2SolvedFullArea u t f χ s z-c*deformedShiftT2OffRealSolved u t f s A D z =
      c*(deformedShiftT2NearAxisSolved u t f χ ε s z+
        deformedShiftT2OffRealSolved u t f s A (S \ D) z) := by
  intro A S D c
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let W (i : Fin n) := deformedShiftT2OuterWeight u t f i s z
  let G (i : Fin n) (p : ℝ × ℝ) :=
    A p*deformedShiftComplexDeletionCovariance μ i (W i) ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let U (i : Fin n) := (deformedShiftMeanSchurDenominator u i t z)^2
  let F₁ (i : Fin n) := deformedShiftT2NearAxisSite u t f χ i ε s z
  let F₂ (i : Fin n) := deformedShiftT2OffRealSite u t f i s A D z
  let F₃ (i : Fin n) := deformedShiftT2OffRealSite u t f i s A (S \ D) z
  have hI (i : Fin n) : Integrable (G i) := by
    obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht hf.continuous.measurable i s hz
    exact integrable_helfferDbarTwice_mul_deletionCovariance i hW (hW₂.integrable (by norm_num))
      hf hχ hfs hχs he hFlat
  have hSite (i : Fin n) : deformedShiftT2FullInner u t f χ i s z = F₁ i+F₂ i+F₃ i :=
    integral_eq_near_add_central_add_outgoing (hI i) q ε h
  have hFull : deformedShiftT2SolvedFullArea u t f χ s z =
      c*((∑ i, F₁ i/U i)/Q+(∑ i, F₂ i/U i)/Q+(∑ i, F₃ i/U i)/Q) := by
    unfold deformedShiftT2SolvedFullArea
    change c*((∑ i, deformedShiftT2FullInner u t f χ i s z/U i)/Q) = _
    simp_rw [hSite,add_div,Finset.sum_add_distrib]
    rw [add_div,add_div]
  rw [hFull]
  change c*((∑ i, F₁ i/U i)/Q+(∑ i, F₂ i/U i)/Q+(∑ i, F₃ i/U i)/Q)-
      c*((∑ i, F₂ i/U i)/Q) = c*((∑ i, F₁ i/U i)/Q+(∑ i, F₃ i/U i)/Q)
  ring

end LevyProbe
