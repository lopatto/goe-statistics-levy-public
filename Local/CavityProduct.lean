module

public import Local.Cavity
public import EntryLaw.CoupledPairs

/-! The exact off-diagonal row and active minor under the iid upper-array law. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- `tiestimateprobability2`: restore the complementary upper entries and zero the deleted site. -/
def paddedCavityMinor {n : ℕ} (i : Fin n)
    (minor : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ) : UpperEntries n :=
  fun a => if h : ¬ IncidentTo i a then minor ⟨a, h⟩ else 0

theorem measurable_zeroSites {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun x : UpperEntries n => zeroSites x S) := by
  apply Measurable.of_eval
  intro a
  by_cases ha : a.1.1 ∈ S ∨ a.1.2 ∈ S
  · simp [zeroSites, ha]
  · simpa [zeroSites, ha] using (measurable_pi_apply a : Measurable fun x : UpperEntries n => x a)

theorem measurable_paddedCavityMinor {n : ℕ} (i : Fin n) :
    Measurable (paddedCavityMinor i) := by
  apply Measurable.of_eval
  intro a
  by_cases h : ¬ IncidentTo i a
  · let k : {a : UpperIndex n // ¬ IncidentTo i a} := ⟨a,h⟩
    have hm : Measurable (fun m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ => m k) :=
      measurable_pi_apply k
    simpa [paddedCavityMinor, h, k] using hm
  · simp [paddedCavityMinor, h]

/-- `tiestimateprobability2`: take the reflected off-diagonal row and the complementary upper entries. -/
def cavitySplit {n : ℕ} (i : Fin n) (x : UpperEntries n) :
    ({a : Fin n // a ≠ i} → ℝ) × ({a : UpperIndex n // ¬ IncidentTo i a} → ℝ) :=
  (fun j => symmetricFill x i j, fun a => x a)

theorem paddedCavityMinor_cavitySplit {n : ℕ} (i : Fin n) (x : UpperEntries n) :
    paddedCavityMinor i (cavitySplit i x).2 = zeroSites x {i} := by
  funext a
  by_cases h : IncidentTo i a <;> simp [paddedCavityMinor, h, cavitySplit, zeroSites]

theorem minorResolvent_paddedCavityMinor_cavitySplit {n : ℕ} (i : Fin n)
    (x : UpperEntries n) (E η : ℝ) :
    minorResolvent (paddedCavityMinor i (cavitySplit i x).2) i E η =
      minorResolvent x i E η := by
  rw [paddedCavityMinor_cavitySplit]
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hm : (complexifiedMatrix (zeroSites x {i})).submatrix e e =
      (complexifiedMatrix x).submatrix e e := by
    ext j k
    change (↑(symmetricFill (zeroSites x {i}) j k) : ℂ) = ↑(symmetricFill x j k)
    simp [j.property, k.property]
  simpa [e, minorResolvent] using
    congrArg (fun M => (M - (((E : ℂ) + (η : ℂ) * Complex.I)) • 1)⁻¹) hm

/-- `tiestimateprobability2`: the split gives independent distributions for
the actual reflected off-diagonal row and the actual active minor. -/
theorem measurePreserving_cavitySplit {n : ℕ} (i : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (cavitySplit i) (Measure.pi fun _ : UpperIndex n => μ)
      ((Measure.pi fun _ : {a : Fin n // a ≠ i} => μ).prod
        (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => μ)) := by
  let J := {a : Fin n // a ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  have hPart := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun j => j ≠ i)
  have hRow : MeasurePreserving (fun row : Fin n → ℝ => fun j : J => row j)
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : J => μ) :=
    measurePreserving_fst.comp hPart
  exact (hRow.prod (MeasurePreserving.id (Measure.pi fun _ : M => μ))).comp
    (measurePreserving_upperPairs_row_minor μ i)

end LevyProbe
