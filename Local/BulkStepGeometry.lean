module

public import Local.RemovalDenominatorComparison
import Gaussian.GOEStart
import EntryLaw.CoupledPairs
import Mathlib.Topology.Compactness.Compact

/-! Geometry of the scalar window and the actual denominator event. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace LevyProbe

/-- The away-from-zero window has a positive lower spectral modulus
and a finite upper modulus at every height in the corridor. -/
theorem exists_bulkCorridor_norm_bounds {lo hi H : ℝ} (hzero : 0 ∉ Icc lo hi) (hH : 0 ≤ H) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ E ∈ Icc lo hi, ∀ η ∈ Icc 0 H,
        a ≤ ‖((E : ℂ)+Complex.I*(η : ℂ))‖ ∧ ‖((E : ℂ)+Complex.I*(η : ℂ))‖ ≤ B := by
  have ha : ∃ a > (0 : ℝ), ∀ E ∈ Icc lo hi, a ≤ |E| := by
    by_cases hlo : 0 < lo
    · exact ⟨lo,hlo,fun E hE => hE.1.trans (le_abs_self E)⟩
    · have hhi : hi < 0 := lt_of_not_ge (fun h => hzero ⟨le_of_not_gt hlo,h⟩)
      exact ⟨-hi,neg_pos.mpr hhi,fun E hE => (neg_le_neg hE.2).trans (neg_le_abs E)⟩
  obtain ⟨a,ha,hLower⟩ := ha
  let R := max |lo| |hi|
  let B := R+H+1
  have hR : 0 ≤ R := (abs_nonneg lo).trans (le_max_left _ _)
  refine ⟨a,B,ha,by dsimp [B]; linarith only [hR,hH],?_⟩
  intro E hE η hη
  let z : ℂ := (E : ℂ)+Complex.I*(η : ℂ)
  have hzre : z.re = E := by simp [z,Complex.mul_re]
  have hAbs : |E| ≤ R := by
    apply abs_le.2
    exact ⟨(neg_le_neg (le_max_left |lo| |hi|)).trans ((neg_abs_le lo).trans hE.1),
      hE.2.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
  refine ⟨(hLower E hE).trans (by simpa only [hzre] using Complex.abs_re_le_norm z),?_⟩
  have hnorm := norm_add_le (E : ℂ) (Complex.I*(η : ℂ))
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη.1] at hnorm
  exact hnorm.trans (by dsimp [B]; linarith only [hAbs,hη.2])

/-- The actual removed-matrix cap failure is contained in the pullback of
the complement of the coupled three-denominator event. -/
theorem measureReal_bulkDiagonalFailure_le_lambda {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (E η ℓ : ℝ) (hη : 0 < η) (hℓ : 0 < ℓ) :
    (removedLaw p law n).real {x | ∃ i, ℓ⁻¹ < ‖diagonalResolvent x i E η‖} ≤
      (coupledUpperPairs law n).real (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ)ᶜ := by
  let S : Set (UpperEntries n) := {x | ∃ i, ℓ⁻¹ < ‖diagonalResolvent x i E η‖}
  let P := coupledUpperPairs law n
  let Λ := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
  have hS : MeasurableSet S := by
    have h : S = ⋃ i : Fin n, {x | ℓ⁻¹ < ‖diagonalResolvent x i E η‖} := by
      ext x
      simp [S]
    rw [h]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (continuous_resolventEntry i i E η hη.ne').norm.measurable
  let _ : IsProbabilityMeasure P := coupledUpperPairs_isProbabilityMeasure law n
  change (removedLaw p law n).real S ≤ P.real Λᶜ
  rw [← removedLawAtCutoff_project p law n, ← map_coupledUpperPairs_removed p.toRemovalCutoff law n]
  change (P.map (removedFromPairs p.toRemovalCutoff (n := n))).real S ≤ _
  rw [map_measureReal_apply (measurable_removedFromPairs p.toRemovalCutoff n) hS]
  refine measureReal_mono ?_ (measure_ne_top P _)
  rintro x ⟨i,hi⟩ hx
  let D := removedFullDenominator p x i E η
  have hG : x ∈ cavityDenominatorsGood p.toRemovalCutoff ∅ i E η ℓ :=
    mem_iInter.mp (mem_iInter.mp hx ⟨∅,Finset.card_empty⟩) ⟨i,Finset.notMem_empty _⟩
  have hRe : ℓ ≤ D.re := hG.2.2
  have hNorm : ℓ ≤ ‖D‖ := hRe.trans (Complex.re_le_norm _)
  have hEq := neg_I_mul_diagonalResolvent_eq_inv_removedFullDenominator p x i E η hη.ne'
  have hBound : ‖diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η‖ ≤ ℓ⁻¹ := by
    calc
      _ = ‖-Complex.I*diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η‖ := by simp [norm_mul]
      _ = ‖D‖⁻¹ := by rw [hEq,norm_inv]
      _ ≤ _ := inv_anti₀ hℓ hNorm
  exact (not_lt_of_ge hBound) hi

end LevyProbe
