module

public import Local.Concentration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic

/-! Group independent upper entries into the lower blocks used by bounded differences. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

private def lowerIndexEquiv (n : ℕ) :
    (Σ i : Fin n, {j : Fin n // j ≤ i}) ≃ UpperIndex n where
  toFun p := ⟨(p.2.val,p.1), p.2.property⟩
  invFun a := ⟨a.1.2, ⟨a.1.1,a.property⟩⟩
  left_inv := by rintro ⟨i,⟨j,hj⟩⟩; rfl
  right_inv := by rintro ⟨⟨j,i⟩,hj⟩; rfl

/-- `fgjjnear`: the product law within one lower block for specified upper marginals. -/
def lowerBlockLaw {n : ℕ} (μ : UpperIndex n → Measure ℝ) (i : Fin n) : Measure (LowerEntryBlock i) :=
  Measure.pi fun j : {j : Fin n // j ≤ i} => μ ⟨(j,i), j.property⟩

instance {n : ℕ} (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (i : Fin n) : IsProbabilityMeasure (lowerBlockLaw μ i) := by
  unfold lowerBlockLaw
  infer_instance

/-- `fgjjnear`: the lower block product realizes the original upper product measure. -/
theorem measurePreserving_upperFromLowerBlocks {n : ℕ}
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)] :
    MeasurePreserving upperFromLowerBlocks (Measure.pi (lowerBlockLaw μ)) (Measure.pi μ) := by
  let e := lowerIndexEquiv n
  let uncurry := (MeasurableEquiv.piCurry (fun (i : Fin n) (_j : {j : Fin n // j ≤ i}) => ℝ)).symm
  have hCurry : MeasurePreserving uncurry (Measure.pi (lowerBlockLaw μ))
      (Measure.pi fun a => μ (e a)) := by
    refine ⟨uncurry.measurable, ?_⟩
    have h := Measure.infinitePi_map_piCurry_symm
      (fun (i : Fin n) (j : {j : Fin n // j ≤ i}) => μ ⟨(j,i), j.property⟩)
    unfold lowerBlockLaw
    simpa only [Measure.infinitePi_eq_pi, uncurry, e, lowerIndexEquiv, Equiv.coe_fn_mk] using h
  have hReindex := measurePreserving_piCongrLeft μ e
  convert hReindex.comp hCurry using 1
  funext b a
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- `fgjjnear`: diagonal-resolvent average concentration under independent,
possibly nonidentically distributed, upper entries. -/
theorem measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product {n : ℕ} (hn : 0 < n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (E η : ℝ) (hη : 0 < η) {f : ℂ → ℝ} {L : ℝ≥0}
    (hL : 0 < L) (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |diagonalTestAverage x E η f -
      ∫ y, diagonalTestAverage y E η f ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-(n : ℝ) * η^2 * t^2 / (8*(L : ℝ)^2)) := by
  let P := Measure.pi (lowerBlockLaw μ)
  let A (x : UpperEntries n) := diagonalTestAverage x E η f
  let B (i : Fin n) (b : ∀ j : Fin n, LowerEntryBlock j) := b i
  have hB : iIndepFun B P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hBm (i : Fin n) : AEMeasurable (B i) P := (measurable_pi_apply i).aemeasurable
  have hA : Measurable A := measurable_diagonalTestAverage E η hη.ne' hf.continuous.measurable
  let S := {x : UpperEntries n | t ≤ |A x - ∫ y, A y ∂(Measure.pi μ)|}
  have hDiff : Measurable (fun x => A x - ∫ y, A y ∂(Measure.pi μ)) :=
    hA.sub_const _
  have hAbs : Measurable (fun x => |A x - ∫ y, A y ∂(Measure.pi μ)|) := by
    simpa only [Real.norm_eq_abs] using hDiff.norm
  have hS : MeasurableSet S := measurableSet_le measurable_const hAbs
  have hMap := measurePreserving_upperFromLowerBlocks μ
  have hInt :
      (∫ b, A (upperFromLowerBlocks b) ∂P) = ∫ x, A x ∂(Measure.pi μ) := by
    rw [← integral_map hMap.measurable.aemeasurable hA.aestronglyMeasurable, hMap.map_eq]
  have hTail := measureReal_abs_diagonalTestAverage_sub_integral_le_of_independent_blocks
    hn B hB hBm E η hη hL hf ht
  change P.real {b | t ≤ |A (upperFromLowerBlocks b) -
    ∫ b', A (upperFromLowerBlocks b') ∂P|} ≤ _ at hTail
  rw [hInt] at hTail
  change P.real (upperFromLowerBlocks ⁻¹' S) ≤ _ at hTail
  rwa [← map_measureReal_apply hMap.measurable hS, hMap.map_eq] at hTail

end LevyProbe
