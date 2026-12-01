module

public import Limiting.AngularDiagonalProfile
public import Limiting.AngularSmoothing
public import Local.ConcentrationProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real component tests for the smoothed weighted angular diagonal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Real

namespace LevyProbe

private def shiftedAngularTestProfile {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s)
    (η ε : ℝ) (w : ℂ) : AngularProfilePair :=
  if h : 0 ≤ (angularDiagonalArgument η ε w).re then
    angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
      ⟨angularDiagonalArgument η ε w, h⟩
  else 0

private theorem shiftedAngularTestProfile_diagonal {n : ℕ} {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η)
    {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) (x : UpperEntries n) :
    shiftedAngularTestProfile hp hp₁ hs η ε (diagonalResolvent x j E η) =
      angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
        (angularDiagonalCoefficient E η hη ε hε j x) := by
  unfold shiftedAngularTestProfile
  exact dite_eq_left (angularDiagonalCoefficient E η hη ε hε j x).property

private theorem exists_angularDiagonalComponentExtensions {p s η ε : ℝ} (hp : 0 < p)
    (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p) (hη : 0 < η)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (L : AngularProfilePair →L[ℂ] ℂ)
    (hL : ∀ A, ‖L A‖ ≤ ‖A‖) :
    let C := Real.toNNReal (6 * p * ε ^ (s - 1) * η)
    ∃ fr fi : ℂ → ℝ, LipschitzWith C fr ∧ LipschitzWith C fi ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ η⁻¹ →
        fr w = (L (shiftedAngularTestProfile hp hp₁ hs η ε w)).re ∧
        fi w = (L (shiftedAngularTestProfile hp hp₁ hs η ε w)).im := by
  let C := Real.toNNReal (6 * p * ε ^ (s - 1) * η)
  let S : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ ≤ η⁻¹}
  let A (w : ℂ) := L (shiftedAngularTestProfile hp hp₁ hs η ε w)
  have hC : (C : ℝ) = 6 * p * ε ^ (s - 1) * η := Real.coe_toNNReal _ (by positivity)
  have hLip : LipschitzOnWith C A S := by
    apply lipschitzOnWith_iff_norm_sub_le.2
    intro w hw v hv
    let x := angularDiagonalArgument η ε w
    let y := angularDiagonalArgument η ε v
    have hX : ε ≤ x.re := by
      rw [show x.re = η * w.im + ε from angularDiagonalArgument_re η ε w]
      exact le_add_of_nonneg_left (mul_nonneg hη.le hw.1)
    have hY : ε ≤ y.re := by
      rw [show y.re = η * v.im + ε from angularDiagonalArgument_re η ε v]
      exact le_add_of_nonneg_left (mul_nonneg hη.le hv.1)
    let X : AngularHalfPlane := ⟨x, hε.le.trans hX⟩
    let Y : AngularHalfPlane := ⟨y, hε.le.trans hY⟩
    have hNorm (z : ℂ) (hz : z ∈ S) : ‖angularDiagonalArgument η ε z‖ ≤ 2 :=
      (norm_angularDiagonalArgument_le hη hε.le hz.2).trans (by linarith)
    have hP := norm_angularWeightedProfilePair_sub_le_shift hp hp₁ hs hsP hε hε₁ X Y hX hY (hNorm w hw) (hNorm v hv)
    have hEq : ‖(X : ℂ) - (Y : ℂ)‖ = η * ‖w - v‖ := norm_angularDiagonalArgument_sub hη.le w v
    rw [hEq] at hP
    unfold A shiftedAngularTestProfile
    rw [dite_eq_left X.property, dite_eq_left Y.property, ← map_sub, hC]
    exact ((hL _).trans hP).trans_eq (by ring)
  have hr : LipschitzOnWith C (fun z => (A z).re) S := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((lipschitzOnWith_iff_norm_sub_le.1 hLip) hx hy)
  have hi : LipschitzOnWith C (fun z => (A z).im) S := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
    rw [Real.norm_eq_abs, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((lipschitzOnWith_iff_norm_sub_le.1 hLip) hx hy)
  obtain ⟨fr, hfr, heR⟩ := hr.extend_real
  obtain ⟨fi, hfi, heI⟩ := hi.extend_real
  exact ⟨fr, fi, hfr, hfi, fun w hw hW => ⟨(heR ⟨hw, hW⟩).symm, (heI ⟨hw, hW⟩).symm⟩⟩

/-- The real bounded-difference estimate, in the form used for the angular lift. -/
def AngularDiagonalScalarTail {n : ℕ} (μ : Measure (UpperEntries n)) (E η : ℝ) : Prop :=
  ∀ (f : ℂ → ℝ) {L : ℝ≥0}, 0 < L → LipschitzWith L f → ∀ {t : ℝ}, 0 ≤ t →
    μ.real {x | t ≤ |diagonalTestAverage x E η f - ∫ y, diagonalTestAverage y E η f ∂μ|} ≤
      2 * Real.exp (-(n : ℝ) * η ^ 2 * t ^ 2 / (8 * (L : ℝ) ^ 2))

theorem angularDiagonalScalarTail_of_upper_product {n : ℕ} (hn : 0 < n)
    (ν : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    (E η : ℝ) (hη : 0 < η) : AngularDiagonalScalarTail (Measure.pi ν) E η := by
  intro f L hL hLip t ht
  exact measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn ν E η hη hL hLip ht

/-- At one angular direction, the exact smoothed profile has the complex analogue
of the diagonal bounded-difference tail. -/
theorem measureReal_norm_smoothedAngularDiagonalEval_le {n : ℕ} (hn : 0 < n)
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ] (E η : ℝ) (hη : 0 < η)
    (hTail : AngularDiagonalScalarTail μ E η) {p s ε t : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : 0 ≤ t) (L : AngularProfilePair →L[ℂ] ℂ)
    (hL : ∀ a, ‖L a‖ ≤ ‖a‖) :
    let S := angularDiagonalAverage hp hp₁ hs E η hη ε hε.le
    μ.real {x | t ≤ ‖L (S x - ∫ y, S y ∂μ)‖} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2)) := by
  dsimp only
  let S := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε.le
  let T := (6 * p * ε ^ (s - 1) * η)
  let C := Real.toNNReal T
  have hC : (C : ℝ) = T := Real.coe_toNNReal _ (by unfold T; positivity)
  have hCp : 0 < C := NNReal.coe_pos.mp (hC ▸ (by unfold T; positivity : 0 < T))
  let M := ∫ y, S y ∂μ
  let U (x : UpperEntries n) := L (S x - M)
  have hI : Integrable S μ := integrable_angularDiagonalAverage hn hp hp₁ hs E η hη hε.le μ
  have hLI : Integrable (fun x => L (S x)) μ := (L.restrictScalars ℝ).integrable_comp hI
  obtain ⟨fr, fi, hfr, hfi, hExt⟩ := exists_angularDiagonalComponentExtensions hp hp₁ hs hsP hη hε hε₁ L hL
  have hDiag (x : UpperEntries n) :
      (L (S x)).re = diagonalTestAverage x E η fr ∧ (L (S x)).im = diagonalTestAverage x E η fi := by
    have hTerm (j : Fin n) :=
      hExt (diagonalResolvent x j E η) (diagonalResolvent_im_pos x j E η hη).le
        (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j E η hη)
    simp_rw [shiftedAngularTestProfile_diagonal hp hp₁ hs E η hη hε.le] at hTerm
    unfold S angularDiagonalAverage diagonalTestAverage
    rw [angularWeightedAverage_eval]
    simp only [mul_one, Complex.div_natCast_re, Complex.div_natCast_im, Complex.re_sum, Complex.im_sum,
      (hTerm _).1, (hTerm _).2, and_self]
  have hComm : L M = ∫ y, L (S y) ∂μ :=
    ((L.restrictScalars ℝ).integral_comp_comm hI).symm
  have hRe (x : UpperEntries n) : (U x).re =
      diagonalTestAverage x E η fr - ∫ y, diagonalTestAverage y E η fr ∂μ := by
    unfold U
    have hEq : (∫ y, (L (S y)).re ∂μ) = (∫ y, L (S y) ∂μ).re := integral_re hLI
    rw [map_sub, Complex.sub_re, hComm, ← hEq]
    simp_rw [(hDiag _).1]
  have hIm (x : UpperEntries n) : (U x).im =
      diagonalTestAverage x E η fi - ∫ y, diagonalTestAverage y E η fi ∂μ := by
    unfold U
    have hEq : (∫ y, (L (S y)).im ∂μ) = (∫ y, L (S y) ∂μ).im := integral_im hLI
    rw [map_sub, Complex.sub_im, hComm, ← hEq]
    simp_rw [(hDiag _).2]
  have hSub : {x | t ≤ ‖U x‖} ⊆ {x | t / 2 ≤ |(U x).re|} ∪ {x | t / 2 ≤ |(U x).im|} := by
    intro x hx
    change t / 2 ≤ |(U x).re| ∨ t / 2 ≤ |(U x).im|
    by_contra hn
    push Not at hn
    have h := Complex.norm_le_abs_re_add_abs_im (U x)
    change t ≤ ‖U x‖ at hx
    linarith [hn.1, hn.2]
  have hR := hTail fr hCp hfr (show 0 ≤ t / 2 by positivity)
  have hI' := hTail fi hCp hfi (show 0 ≤ t / 2 by positivity)
  have hExp : -(n : ℝ) * η ^ 2 * (t / 2) ^ 2 / (8 * (C : ℝ) ^ 2) =
      -(n : ℝ) * t ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2) := by
    rw [hC]
    unfold T
    have hE := (Real.rpow_pos_of_pos hε (s - 1)).ne'
    field_simp
    ring
  change μ.real {x | t ≤ ‖U x‖} ≤ _
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  simp_rw [hRe, hIm]
  rw [← hExp]
  exact (add_le_add hR hI').trans_eq (by ring)

end LevyProbe
