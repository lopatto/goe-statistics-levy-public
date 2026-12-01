module

public import EntryLaw.StableCavityAngularConditional

/-! Tower property and exact product law for the actual minor transform. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The frozen inverse transform on an unreduced array and independent Gaussian marks. -/
def stableCavityGaussianUpsilon {α r : ℝ} (hα : α ∈ Ioo 0 2) (hr : 0 < r)
    (hs : 0 < r+α/2-1) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) : AngularProfilePair :=
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  frozenStableUpsilonProfile hα.1 hα.2 hr hs (stableScale α) n hz
    (fun j : {j : Fin n // j ≠ i} => rotatedDiagonalResolvent (zeroSites gx.2 {i}) j E η hη) gx.1

theorem norm_stableCavityGaussianUpsilon_le {α r : ℝ} (hα : α ∈ Ioo 0 2) (hr : 0 < r)
    (hs : 0 < r+α/2-1) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) :
    ‖stableCavityGaussianUpsilon hα hr hs i E η hη gx‖ ≤ Real.Gamma (1-α/2)*(2*η^(-α/2)) := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  simpa only [stableCavityGaussianUpsilon,z,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add] using
    norm_frozenStableUpsilonProfile_le hα.1 hα.2 hr hs (stableScale α) n hz
      (fun j : {j : Fin n // j ≠ i} => rotatedDiagonalResolvent (zeroSites gx.2 {i}) j E η hη) gx.1

theorem integrable_stableCavityGaussianUpsilon {α r : ℝ} (hα : α ∈ Ioo 0 2) (hr : 0 < r)
    (hs : 0 < r+α/2-1) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (μ : Measure (({j : Fin n // j ≠ i} → ℝ) × UpperEntries n)) [IsFiniteMeasure μ] :
    Integrable (stableCavityGaussianUpsilon hα hr hs i E η hη) μ := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  refine integrable_frozenStableUpsilonProfile hα.1 hα.2 hr hs (stableScale α) n hz ?_ measurable_fst
  exact Measurable.of_eval fun j => (measurable_rotatedDiagonalResolvent j.val E η hη).comp
    ((measurable_zeroSites {i}).comp measurable_snd)

/-- The actual stable-replacement mean is the mean of the frozen transform
under the genuine independent Gaussian marks and removal matrix. -/
theorem integral_stableCavityAngularProfile_eq_gaussianUpsilon {α r : ℝ}
    (hα : α ∈ Ioo 0 2) (hr : 0 < r) (hs : 0 < r+α/2-1) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    let P := coupledUpperPairs law n
    let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
    let Q := removedLawAtCutoff p law n
    (∫ x, stableCavityAngularProfile hα hr hs p i E η hη x ∂P) =
      ∫ gx, stableCavityGaussianUpsilon hα hr hs i E η hη gx ∂G.prod Q := by
  intro P G Q
  let U := stableCavityGaussianUpsilon hα hr hs i E η hη
  let F := stableCavityAngularProfile hα hr hs p i E η hη
  let removed : (UpperIndex n → ℝ × ℝ) → UpperEntries n := removedFromPairs p
  have hR : Measurable removed := measurable_removedFromPairs p n
  have hM : Measurable (fun x => zeroSites (removed x) {i}) := (measurable_zeroSites {i}).comp hR
  have hσ := hM.comap_le
  have hU : Integrable U (G.prod Q) := integrable_stableCavityGaussianUpsilon hα hr hs i E η hη _
  have hMap : P.map removed = Q := map_coupledUpperPairs_removed p law n
  have hSlice : AEStronglyMeasurable (fun y => ∫ g, U (g,y) ∂G) (P.map removed) := by
    rw [hMap]
    exact hU.integral_prod_right.aestronglyMeasurable
  have hCE : P[F | _] =ᵐ[P] fun x => ∫ g, U (g,removed x) ∂G :=
    condExp_stableCavityAngularProfile_eq_frozenUpsilon hα hr hs p law i E η hη
  calc
    _ = ∫ x, P[F | _] x ∂P := (integral_condExp hσ).symm
    _ = ∫ x, ∫ g, U (g,removed x) ∂G ∂P := integral_congr_ae hCE
    _ = ∫ y, ∫ g, U (g,y) ∂G ∂Q := by rw [← hMap,integral_map hR.aemeasurable hSlice]
    _ = _ := (integral_prod_symm U hU).symm

end LevyProbe
