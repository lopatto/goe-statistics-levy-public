module

public import EntryLaw.SmallAlphaAngularRank

/-! Padded-minor product law and centered angular empirical profiles. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Deleting sites retains independent upper entries, with point masses on the
coordinates that were padded with zero. -/
def paddedUpperMarginal {n : ℕ} (S : Finset (Fin n)) (μ : UpperIndex n → Measure ℝ)
    (a : UpperIndex n) : Measure ℝ :=
  if a.1.1 ∈ S ∨ a.1.2 ∈ S then Measure.dirac 0 else μ a

instance isProbabilityMeasure_paddedUpperMarginal {n : ℕ} (S : Finset (Fin n))
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)] (a : UpperIndex n) :
    IsProbabilityMeasure (paddedUpperMarginal S μ a) := by
  unfold paddedUpperMarginal
  split <;> infer_instance

theorem map_zeroSites_upper_product {n : ℕ} (S : Finset (Fin n)) (μ : UpperIndex n → Measure ℝ)
    [∀ a, IsProbabilityMeasure (μ a)] :
    (Measure.pi μ).map (fun x => zeroSites x S) = Measure.pi (paddedUpperMarginal S μ) := by
  let f (a : UpperIndex n) (x : ℝ) := if a.1.1 ∈ S ∨ a.1.2 ∈ S then 0 else x
  have hf (a : UpperIndex n) : Measurable (f a) := by
    by_cases ha : a.1.1 ∈ S ∨ a.1.2 ∈ S
    · simp [f,ha]
    · simp only [f,ite_eq_right ha]
      fun_prop
  change (Measure.pi μ).map (fun x a => f a (x a)) = _
  rw [Measure.pi_map_pi (fun a => (hf a).aemeasurable)]
  congr 1
  funext a
  by_cases ha : a.1.1 ∈ S ∨ a.1.2 ∈ S
  · simp [f,paddedUpperMarginal,ha,Measure.map_const]
  · simp [f,paddedUpperMarginal,ha]

theorem stronglyMeasurable_angularDiagonalEmpirical {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (n : ℕ) (E η : ℝ) (hη : 0 < η) :
    StronglyMeasurable (fun x : UpperEntries n => angularDiagonalEmpirical hβ hβ₁ hs x E η hη) := by
  have hSM := (continuous_angularWeightedProfilePair hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)).stronglyMeasurable
  have hJ (j : Fin n) : StronglyMeasurable (fun x : UpperEntries n => cavityAngularPower hβ hβ₁ hs
      (rotatedDiagonalResolvent x j E η hη)) := hSM.comp_measurable (measurable_rotatedDiagonalResolvent j E η hη)
  exact (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n))
    (fun j _ => hJ j)).const_smul ((n : ℝ)⁻¹)

/-- Removing the deterministic pivot term cancels when centering. This transfers
any tail estimate for the padded upper product to the actual active minor. -/
theorem measureReal_centered_angularMinor_eq_padded {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) {n : ℕ} (i : Fin n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)] (E η : ℝ) (hη : 0 < η) (t : ℝ) :
    let P := Measure.pi μ
    let Q := Measure.pi (paddedUpperMarginal {i} μ)
    let F (x : UpperEntries n) := angularMinorEmpirical hβ hβ₁ hs x i E η hη
    let A (x : UpperEntries n) := angularDiagonalEmpirical hβ hβ₁ hs x E η hη
    P.real {x | t < ‖F x-(∫ y, F y ∂P)‖} = Q.real {x | t < ‖A x-(∫ y, A y ∂Q)‖} := by
  intro P Q F A
  let z (x : UpperEntries n) := zeroSites x {i}
  let c := (n : ℝ)⁻¹ • cavityAngularPower hβ hβ₁ hs
    (rotatedDiagonalResolvent (zeroSites (0 : UpperEntries n) {i}) i E η hη)
  have hz : Measurable z := measurable_zeroSites {i}
  have hMap : P.map z = Q := map_zeroSites_upper_product {i} μ
  have hA : StronglyMeasurable A := stronglyMeasurable_angularDiagonalEmpirical hβ hβ₁ hs n E η hη
  have hAI : Integrable A Q := integrable_angularDiagonalEmpirical hβ hβ₁ hs Q E η hη
  have hF (x : UpperEntries n) : F x = A (z x)-c := by
    simp only [F,A,z,c,angularMinorEmpirical,rotatedDiagonalResolvent_zeroSites_pivot_eq x 0 i E η hη]
  have hAZ : Integrable (fun x => A (z x)) P := by
    exact (show MeasurePreserving z P Q from ⟨hz,hMap⟩).integrable_comp (hA.aestronglyMeasurable) |>.mpr hAI
  have hVal : (∫ x, F x ∂P) = (∫ y, A y ∂Q)-c := by
    simp_rw [hF]
    rw [integral_sub hAZ (integrable_const c), integral_const, ← integral_map hz.aemeasurable
      hA.aestronglyMeasurable, hMap]
    simp
  let B := {x : UpperEntries n | t < ‖A x-(∫ y, A y ∂Q)‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hA.sub stronglyMeasurable_const).norm.measurable
  have hEq : {x | t < ‖F x-(∫ y, F y ∂P)‖} = z ⁻¹' B := by
    ext x
    change t < ‖F x-(∫ y, F y ∂P)‖ ↔ t < ‖A (z x)-(∫ y, A y ∂Q)‖
    rw [hF,hVal,sub_sub_sub_cancel_right]
  change P.real {x | t < ‖F x-(∫ y, F y ∂P)‖} = Q.real B
  rw [hEq,← map_measureReal_apply hz hB,hMap]

end LevyProbe
