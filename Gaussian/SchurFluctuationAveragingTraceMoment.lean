module

public import Gaussian.SchurFluctuationAveragingError
public import Gaussian.SchurFluctuationAveragingResponse
import Gaussian.GOEConditioning
import Local.BulkSpectralVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An averaged trace mean-square estimate from the microscopic Schur response. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- On a diagonal start the deterministic physical Stieltjes transform is
bounded by the reciprocal of the original spectral height. -/
theorem norm_freeStieltjes_diagonal_le_inv_height {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hIm : 0 ≤ (freeStieltjes u s E η).im) :
    ‖freeStieltjes u s E η‖ ≤ η⁻¹ := by
  let w := subordinatePoint u s E η
  let d := fun i => symmetricFill u i i
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hw,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs hη
  have hηw : η ≤ w.im := by
    change η ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs hIm)
  have hPole (i : Fin n) : ‖inversePole d w i‖ ≤ η⁻¹ := by
    unfold inversePole
    rw [norm_inv]
    apply inv_anti₀ hη
    have h := Complex.abs_im_le_norm ((d i : ℂ)-w)
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h
    exact hηw.trans h
  have hSum : ‖∑ i, inversePole d w i‖ ≤ (n : ℝ)*η⁻¹ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hPole i).trans_eq (by simp))
  rw [← hFix,stieltjesVector,Fintype.card_fin]
  change ‖(n : ℂ)⁻¹*∑ i, inversePole d w i‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)).trans_eq (by
    rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul])

/-- For `universalityperturbation2`, the squared trace response has a
microscopic bound on the weak-law event, with an explicit global contribution
from its complement. -/
theorem integral_norm_sq_trace_sub_freeStieltjes_le_microscopic {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    {A c b D ξ : ℝ} (hc : 0 < c) (hb : 0 < b) (hD : 0 ≤ D) (hξ : 0 ≤ ξ)
    (hSmall : (D/c+1)*ξ ≤ 1/2)
    {bad : Set (UpperEntries n)} (hbad : MeasurableSet bad)
    (hp : (gaussianFrom u s).real bad ≤ η) :
    let μ := gaussianFrom u s
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let d := fun i => symmetricFill u i i
    let K := 3*(2*A/c+2*A*(A+D*ξ+3+A)/c^2+(2*A/c)^2)
    let r := 2*A*((D/c+1)*ξ)^2
    c ≤ m₀.im → m₀.im ≤ A → b ≤ (characteristicSlope d s w).re →
    (∀ y ∉ bad, ‖traceResolvent y E η-m₀‖ ≤ D*ξ) →
    (∀ y ∉ bad, ∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ w.im*ξ) →
    (∫ y, ‖traceResolvent y E η-m₀‖^2 ∂μ) ≤
      (2/b^2)*(K*((((n : ℝ)*η)⁻¹)^2)+r^2)+(2*η⁻¹)^2*μ.real bad := by
  intro μ w m₀ d K r hLow hUp hSlope hNear hSchur
  let q (i : Fin n) := (inversePole d w i)^2/(n : ℂ)
  let avg (y : UpperEntries n) := ∑ i, q i*deformedDiagonalSchurError u y s i E η
  let δ (y : UpperEntries n) := traceResolvent y E η-m₀
  let B := (2*η⁻¹)^2
  let F (y : UpperEntries n) := (2/b^2)*(‖avg y‖^2+r^2)
  let G (y : UpperEntries n) := bad.indicator (fun _ : UpperEntries n => B) y
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hA : 0 ≤ A := hc.le.trans (hLow.trans hUp)
  have hηw : η ≤ w.im := by
    change η ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs (hc.le.trans hLow))
  have hcw : c*s ≤ w.im := by
    change c*s ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    linarith only [hη,mul_le_mul_of_nonneg_right hLow hs]
  obtain ⟨_,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs hη
  have hWT : (stieltjesVector d w).im ≤ A := by
    change (stieltjesVector (fun i => symmetricFill u i i) (subordinatePoint u s E η)).im ≤ A
    rw [hFix]
    exact hUp
  have hAvg : MemLp avg 2 μ :=
    memLp_finsetSum _ (fun i _ => (memLp_deformedDiagonalSchurError u hs i E η hη).const_mul (q i))
  have hSq : Integrable (fun y => ‖avg y‖^2) μ := hAvg.integrable_norm_pow'
  have hF : Integrable F μ := (hSq.add (integrable_const _)).const_mul _
  have hG : Integrable G μ := (integrable_const _).indicator hbad
  have hMom : (∫ y, ‖avg y‖^2 ∂μ) ≤ K*((((n : ℝ)*η)⁻¹)^2) :=
    integral_norm_sq_deformedDiagonalSchurErrorPoleAverage_le hn u hDiag hs E η hη
      hNη w m₀ hηw hc hcw hA (mul_nonneg hD hξ) hWT hUp hbad hp hNear
  have hGlobal (y : UpperEntries n) : ‖δ y‖^2 ≤ B := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hM := norm_freeStieltjes_diagonal_le_inv_height hn u hDiag hs hη (hc.le.trans hLow)
    exact ((norm_sub_le _ _).trans (add_le_add
      (norm_traceResolvent_le_inv_height hn y E η hη) hM)).trans_eq (by ring)
  have hLocal (y : UpperEntries n) (hy : y ∉ bad) : ‖δ y‖^2 ≤ F y := by
    have h := norm_deformedTrace_sub_freeStieltjes_le_signedSchurAverage hn u y hDiag hs hη
      hc hb hD hξ hLow hUp hSlope (hNear y hy) (hSchur y hy) hSmall
    have hBound : ‖δ y‖ ≤ (‖avg y‖+r)/b := h
    unfold F
    refine (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans ?_
    rw [div_pow,show 2/b^2*(‖avg y‖^2+r^2) = (2*(‖avg y‖^2+r^2))/b^2 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (‖avg y‖-r)]) (sq_nonneg _)
  have hFG (y : UpperEntries n) : ‖δ y‖^2 ≤ F y+G y := by
    by_cases hy : y ∈ bad
    · unfold G
      rw [Set.indicator_of_mem hy]
      exact (hGlobal y).trans (le_add_of_nonneg_left (by unfold F; positivity))
    · unfold G
      rw [Set.indicator_of_notMem hy,add_zero]
      exact hLocal y hy
  change (∫ y, ‖δ y‖^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ y, F y+G y ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hF.add hG) (Filter.Eventually.of_forall hFG)
    _ = (2/b^2)*((∫ y, ‖avg y‖^2 ∂μ)+r^2)+B*μ.real bad := by
      rw [integral_add hF hG]
      unfold F G
      rw [integral_const_mul,integral_add hSq (integrable_const (r^2)),
        integral_indicator_const B hbad]
      simp [mul_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hMom le_rfl) (by positivity)) le_rfl

end LevyProbe
