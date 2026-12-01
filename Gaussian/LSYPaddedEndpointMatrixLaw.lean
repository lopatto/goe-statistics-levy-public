module

public import Gaussian.LSYPaddedFixedEnergyCoordinates

/-! The enlarged endpoint observed in its normalized matrix coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- The precise normalized Gaussian law after mixing over the actual padded
initial array. The final time is read on the converted physical clock. -/
def normalizedEndpointMatrixLaw (P : Measure Ω) (Q : Measure (DysonPaddedBrownianSamples n))
    (center : Bool → Fin (n+1)) (outer gap : ℝ) (d : Bool → Ω → Fin (n+1) → ℝ)
    (shift : ℝ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ)) : Measure (UpperEntries (2*n+1)) :=
  ((((P.prod Q).map (normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d)
    shift (dysonPaddedEndpointLabel b))).prod (goe (2*n+1))).map
    (fun p : (Fin (2*n+1) → ℝ) × UpperEntries (2*n+1) =>
      diagonalEntries p.1+Real.sqrt (normalizedTime n t).val • p.2))

/-- The normalized padded observation has exactly the ascending spectrum
of the corresponding matrix law, on the same coupling as the native path. -/
theorem hasLaw_normalized_fixedEnergy_endpoint [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift : ℝ) (b : Bool) (t : Icc (0:ℝ) (T:ℝ)) :
    let ν := normalizedEndpointMatrixLaw P Q center outer gap d shift b t
    IsProbabilityMeasure ν ∧
    HasLaw (fun p => R.normalizedPath shift (dysonPaddedEndpointLabel b) p (normalizedTime n t))
      (ν.map ascendingGOEEigenvalue) (P.prod Q) := by
  intro ν
  let M := 2*n+1
  let u := normalizedTime n t
  let a := dysonPaddedEndpointLabel b
  let start := normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) shift a
  let A (p : (Fin M → ℝ) × UpperEntries M) := diagonalEntries p.1+Real.sqrt u.val • p.2
  let F (p : (Fin M → ℝ) × UpperEntries M) := (p.1,ascendingGOEEigenvalue (A p))
  have hD : Measurable (diagonalEntries (n:=M)) := by
    apply Measurable.of_eval
    intro i
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hA : Measurable A := by
    exact (hD.comp measurable_fst).add
      ((Measurable.of_eval fun i => (measurable_pi_apply i).const_mul (Real.sqrt u.val)).comp measurable_snd)
  have hEig := (continuous_ascendingGOEEigenvalues M).measurable
  have hF : Measurable F := measurable_fst.prodMk (hEig.comp hA)
  have hJoint := R.hasLaw_normalized_endpoint shift a u
  have hν : IsProbabilityMeasure ν := by
    unfold ν normalizedEndpointMatrixLaw
    infer_instance
  have hOut := (hasLaw_map (measurable_snd (α := Fin M → ℝ) (β := Fin M → ℝ)).aemeasurable).comp hJoint
  refine ⟨hν,hOut.aemeasurable,hOut.map_eq.trans ?_⟩
  change ((((P.prod Q).map start).prod (goe M)).map F).map Prod.snd =
    (((((P.prod Q).map start).prod (goe M)).map A)).map ascendingGOEEigenvalue
  rw [Measure.map_map measurable_snd hF,Measure.map_map hEig hA]
  rfl

end DysonPaddedPairWindow
end LevyProbe
