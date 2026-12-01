module

public import EntryLaw.StableCavityConditioning
public import EntryLaw.SmallAlphaAngularExpectations
public import Limiting.FrozenUpsilonProfile

/-! The conditional `psiidentity` equality in the weighted angular Banach profile. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The Γ-normalized stable replacement profile in the actual original pair model. -/
def stableCavityAngularProfile {α r : ℝ} (hα : α ∈ Ioo 0 2) (hr : 0 < r)
    (hs : 0 < r+α/2-1) (p : RemovalCutoff α) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (x : UpperIndex n → ℝ × ℝ) : AngularProfilePair :=
  let W := (singleCavityDenominators p i E η x).2.1
  let h := (singleCavityDenominators_re_ge p i E η hη x).2.1
  (Real.Gamma (1-α/2) : ℂ) • inverseAngularProfile (half_pos hα.1) (by linarith [hα.2]) hr hs
    ⟨W,hη.le.trans h⟩

/-- `psiidentity` as an equality of conditional Bochner expectations on the
actual minor σ-algebra, including the weighted derivative component. -/
theorem condExp_stableCavityAngularProfile_eq_frozenUpsilon {α r : ℝ}
    (hα : α ∈ Ioo 0 2) (hr : 0 < r) (hs : 0 < r+α/2-1) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let P := coupledUpperPairs law n
    let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
    let minor (x : UpperIndex n → ℝ × ℝ) := zeroSites (removedFromPairs p x) {i}
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    let hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
    P[(stableCavityAngularProfile hα hr hs p i E η hη) |
      MeasurableSpace.comap minor (inferInstance : MeasurableSpace (UpperEntries n))] =ᵐ[P] fun x =>
      ∫ g, frozenStableUpsilonProfile hα.1 hα.2 hr hs (stableScale α) n hz
        (fun j : {j : Fin n // j ≠ i} => rotatedDiagonalResolvent (minor x) j E η hη) g ∂G := by
  intro P G minor z hz
  let J := {j : Fin n // j ≠ i}
  let β := α/2
  let R := Measure.pi (fun _ : J => scaledStableMarginal α n (law.joint.map Prod.fst))
  let Q := (removedLawAtCutoff p law n).map (fun y => zeroSites y {i})
  let split := stableRowAndRemovalMinor p i
  let D := stableCavitySplitDenominator i E η
  let A (m : UpperEntries n) (j : J) := rotatedDiagonalResolvent m j E η hη
  let Γ : ℂ := Real.Gamma (1-β)
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  let I (rm : (J → ℝ) × UpperEntries n) :=
    angularWeightedProfilePair hβ hβ₁ hr hs (stableRowInverseCoefficient hz (A rm.2) rm.1)
  let H (rm : (J → ℝ) × UpperEntries n) := Γ • I rm
  have hLo rm : η ≤ (D rm).re := stableCavitySplitDenominator_re_ge i E η hη rm
  have hD : Measurable D := measurable_stableCavitySplitDenominator i E η hη
  have hI (rm : (J → ℝ) × UpperEntries n) : I rm =
      inverseAngularProfile hβ hβ₁ hr hs ⟨D rm,hη.le.trans (hLo rm)⟩ := rfl
  let _ : IsProbabilityMeasure (law.joint.map Prod.fst) := law.stable.1
  let _ : IsProbabilityMeasure (scaledStableMarginal α n (law.joint.map Prod.fst)) :=
    isProbabilityMeasure_scaledStableMarginal α n _
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  have hIEq : I = fun rm => inverseAngularProfile hβ hβ₁ hr hs ⟨D rm,hη.le.trans (hLo rm)⟩ := funext hI
  have hIM : StronglyMeasurable I := by
    rw [hIEq]
    exact stronglyMeasurable_inverseAngularProfile hβ hβ₁ hr hs hD.subtype_mk
  have hHM : StronglyMeasurable H := hIM.const_smul Γ
  have hII : Integrable I (R.prod Q) := by
    rw [hIEq]
    exact integrable_inverseAngularProfile_of_re_ge _ hβ hβ₁ hr hs hη hD hLo
  have hHI : Integrable H (R.prod Q) := hII.smul Γ
  have hMP : MeasurePreserving split P (R.prod Q) := measurePreserving_stableRowAndRemovalMinor p law i
  have hCE := condExp_comap_minor_eq_product_kernel hMP hHM hHI
  have hΨ : stableCavityAngularProfile hα hr hs p i E η hη = H ∘ split := by
    funext x
    change Γ • inverseAngularProfile hβ hβ₁ hr hs _ = Γ • I (split x)
    rw [hI]
    congr 2
    apply Subtype.ext
    change (singleCavityDenominators p i E η x).2.1 = D (split x)
    rw [show D (split x) = cavityDenominator E η (stableDiagonalCavitySum p x i E η) from
      stableRowDenominator_stableRowAndRemovalMinor p x i E η hη]
    simp only [singleCavityDenominators, activeStableCavitySum_empty_eq _ _ _ _ _ hη.ne']
  rw [hΨ]
  refine hCE.trans (Filter.Eventually.of_forall fun x => ?_)
  change (∫ r, H (r,minor x) ∂R) = _
  rw [show (∫ r, H (r,minor x) ∂R) = Γ • (∫ r, I (r,minor x) ∂R) from
    integral_smul Γ (fun r => I (r,minor x))]
  exact integral_weightedInverseProfile_scaledStableRow_eq_frozenUpsilonProfile hα.1 hα.2
    (stableScale_pos hα) hr hs law.stable n hz (A (minor x))

end LevyProbe
