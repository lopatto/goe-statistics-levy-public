module

public import EntryLaw.SmallAlphaMomentScales
public import Local.SchurDenominators
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lower denominators and perturbation probabilities for Section 8 moment comparisons. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The three actual active denominators for a single deletion agree with the
Section 8 cavity variables, so their shared bad set has the three-tail bound. -/
theorem measureReal_bad_single_cavityDenominators_le {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i : Fin n) (E η ℓ : ℝ) (hη : 0 < η) {b : ℝ}
    (hR : (coupledUpperPairs law n).real {x | (diagonalCavitySum (removedFromPairs p x) i E η).im < ℓ} ≤ b)
    (hS : (coupledUpperPairs law n).real {x | (stableDiagonalCavitySum p x i E η).im < ℓ} ≤ b)
    (hF : (coupledUpperPairs law n).real {x | (diagonalCavitySum (removedFromPairs p x) i E η -
      singleSiteCavityError (removedFromPairs p x) i E η).im < ℓ} ≤ b) :
    (coupledUpperPairs law n).real (cavityDenominatorsGood p ∅ i E η ℓ)ᶜ ≤ 3*b := by
  let S (x : UpperIndex n → ℝ × ℝ) := diagonalCavitySum (removedFromPairs p x) i E η
  let Z (x : UpperIndex n → ℝ × ℝ) := stableDiagonalCavitySum p x i E η
  let T (x : UpperIndex n → ℝ × ℝ) := singleSiteCavityError (removedFromPairs p x) i E η
  let BR : Set (UpperIndex n → ℝ × ℝ) := {x | (S x).im < ℓ}
  let BS : Set (UpperIndex n → ℝ × ℝ) := {x | (Z x).im < ℓ}
  let BF : Set (UpperIndex n → ℝ × ℝ) := {x | (S x-T x).im < ℓ}
  have hSub : (cavityDenominatorsGood p ∅ i E η ℓ)ᶜ ⊆ BR ∪ (BS ∪ BF) := by
    intro x hx
    by_contra h
    have h₁ : ℓ ≤ (S x).im := le_of_not_gt (fun hh => h (Or.inl hh))
    have h₂ : ℓ ≤ (Z x).im := le_of_not_gt (fun hh => h (Or.inr (Or.inl hh)))
    have h₃ : ℓ ≤ (S x-T x).im := le_of_not_gt (fun hh => h (Or.inr (Or.inr hh)))
    apply hx
    change ℓ ≤ (cavityDenominator E η (activeRemovedCavitySum p x ∅ i E η)).re ∧ _
    simp only [activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne',
      activeStableCavitySum_empty_eq _ _ _ _ _ hη.ne', activePivotError_empty_eq _ _ _ _ hη.ne',
      cavityDenominator_re_eq]
    exact ⟨h₁.trans (le_add_of_nonneg_left hη.le),h₂.trans (le_add_of_nonneg_left hη.le),
      h₃.trans (le_add_of_nonneg_left hη.le)⟩
  let P := coupledUpperPairs law n
  calc
    _ ≤ P.real (BR ∪ (BS ∪ BF)) := measureReal_mono hSub
    _ ≤ P.real BR+(P.real BS+P.real BF) :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ _ := by linarith only [show P.real BR ≤ b from hR,show P.real BS ≤ b from hS,show P.real BF ≤ b from hF]

/-- The rotated Schur resolvent is the reciprocal of the full active denominator. -/
theorem negI_mul_diagonalResolvent_eq_cavityDenominator_inv {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    -Complex.I*diagonalResolvent x i E η =
      (cavityDenominator E η (diagonalCavitySum x i E η-singleSiteCavityError x i E η))⁻¹ := by
  let W := ((E : ℂ)+(η : ℂ)*Complex.I)+(diagonalCavitySum x i E η-singleSiteCavityError x i E η)
  have h : (singleSiteCavityError x i E η - ((E : ℂ)+(η : ℂ)*Complex.I) - diagonalCavitySum x i E η) = -W := by
    dsimp only [W]
    ring
  rw [diagonalResolvent_eq_cavity_reciprocal x i E η hη, h, inv_neg, cavityDenominator]
  change -Complex.I*(-W⁻¹) = (-Complex.I*W)⁻¹
  by_cases hW : W = 0
  · simp [hW]
  · field_simp [hW, Complex.I_ne_zero]
    simp

/-- For a positive-real-part denominator, its reciprocal power agrees with the
negative power in the analytic branch. -/
theorem inv_cpow_of_re_pos {z : ℂ} (hz : 0 < z.re) (k : ℝ) :
    z⁻¹^(k : ℂ) = z^(-(k : ℝ) : ℂ) := by
  rw [Complex.inv_cpow z _ ((Complex.arg_lt_pi_iff.mpr (Or.inl hz.le)).ne), Complex.cpow_neg]

/-- On the Section 8 height scale the normalized heavy-tail threshold and its
probability have the two powers used in Proposition `expectationsst`. -/
theorem measureReal_paired_singleSite_error_le_smallAlpha_scale {α η₀ : ℝ}
    (hα : α ∈ Ioo 0 2) (hη₀ : 0 < η₀) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (i : Fin n) (E η : ℝ),
      0 < η → η ≤ η₀ → (n : ℝ)^(-(1/2 : ℝ)) ≤ η →
      let H := (n : ℝ)*η^2
      let v := C*H^(-(1/4 : ℝ))
      (coupledUpperPairs law n).real {x | v ≤ ‖activePivotError (removedFromPairs p x) ∅ i E η‖} ≤
        C*H^(-α/8) ∧ v ≤ C*H^(-α/8) := by
  obtain ⟨C,hC,h⟩ := measureReal_removed_singleSiteCavityError_heavy_tail hα hη₀ p law
  refine ⟨C,hC,?_⟩
  intro n hn i E η hη hηmax hHeight H v
  let t := H^(1/4 : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH : 0 < H := mul_pos hn' (sq_pos_of_pos hη)
  have hNη : (Real.sqrt n)⁻¹ ≤ η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn'.le]
    exact hHeight
  have hOne : 1 ≤ H := by
    have hh := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hNη (2 : ℕ)
    rw [inv_pow, Real.sq_sqrt hn'.le] at hh
    simpa only [H,mul_comm] using (inv_le_iff_one_le_mul₀ hn').mp hh
  have ht : 1 ≤ t := Real.one_le_rpow hOne (by norm_num)
  have ht₁ := h n hn i E η t hη hηmax ht
  have hv : C*t/(Real.sqrt n*η) = v := by
    have he : Real.sqrt n*η = H^(1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hn'.le, Real.sqrt_sq_eq_abs, abs_of_pos hη]
    rw [he]
    dsimp only [t,v]
    rw [div_eq_mul_inv, ← Real.rpow_neg hH.le, mul_assoc, ← Real.rpow_add hH]
    norm_num
  have htPow : t^(-α/2) = H^(-α/8) := by
    dsimp only [t]
    rw [← Real.rpow_mul hH.le]
    congr 1
    ring
  have hM : MeasurableSet {x : UpperEntries n | v ≤ ‖singleSiteCavityError x i E η‖} := by
    have hEntry (j k : {j : Fin n // j ≠ i}) := measurable_minorResolvent_apply i j k E η hη.ne'
    have hrow (j : {j : Fin n // j ≠ i}) : Measurable (fun x : UpperEntries n => symmetricFill x i j) :=
      measurable_pi_apply (rowUpperIndex i j)
    have hO := measurable_offDiagonalQuadratic_comp _ _ hEntry hrow
    have hdiag : Measurable (fun x : UpperEntries n => (symmetricFill x i i : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex i i))
    exact measurableSet_le measurable_const (hdiag.sub hO).norm
  rw [hv, htPow] at ht₁
  have hMap : (coupledUpperPairs law n).map (removedFromPairs p) = removedLawAtCutoff p law n :=
    map_coupledUpperPairs_removed p law n
  rw [← hMap, map_measureReal_apply (measurable_removedFromPairs p n) hM] at ht₁
  refine ⟨?_,?_⟩
  · simp_rw [activePivotError_empty_eq _ _ _ _ hη.ne']
    exact ht₁
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOne (by linarith [hα.2])) hC.le


/-- The second diagonal moment also bounds the first diagonal norm moment. -/
theorem integral_norm_diagonalResolvent_le_sqrt_second {n : ℕ}
    (P : Measure (UpperEntries n)) [IsProbabilityMeasure P] (i : Fin n) (E η : ℝ) (hη : 0 < η)
    {M : ℝ} (hM : (∫ x, ‖diagonalResolvent x i E η‖^2 ∂P) ≤ M) :
    (∫ x, ‖diagonalResolvent x i E η‖ ∂P) ≤ Real.sqrt M := by
  let f (x : UpperEntries n) := ‖diagonalResolvent x i E η‖
  have hMeas : Measurable f := (continuous_resolventEntry i i E η hη.ne').norm.measurable
  have hBound (x : UpperEntries n) : f x ≤ 1/η := norm_diagonalResolvent_le_inv x i E η hη
  have hFi : Integrable f P := (integrable_const (1/η)).mono' hMeas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      have h : 0 ≤ f x := norm_nonneg _
      simpa only [Real.norm_of_nonneg h] using hBound x)
  have hFp : Integrable ((fun y : ℝ => y^(2 : ℝ)) ∘ f) P := by
    refine (integrable_const ((1/η)^2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    change ‖f x^(2 : ℝ)‖ ≤ _
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBound x) _
  have hJ := (convexOn_rpow (p := 2) (by norm_num)).map_integral_le
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (2 : ℝ))).continuousOn isClosed_Ici
    (ae_of_all _ fun x => norm_nonneg (diagonalResolvent x i E η)) hFi hFp
  have hSq : (∫ x, f x ∂P)^2 ≤ M := by
    simp only [Real.rpow_two] at hJ
    exact hJ.trans hM
  exact ((Real.le_sqrt (integral_nonneg (fun x => norm_nonneg (diagonalResolvent x i E η)))
    ((sq_nonneg _).trans hSq)).2 hSq)

/-- `siestimate2`: use the actual coupled row change at its `N⁻⁴ᶿ` threshold. -/
theorem eventually_measureReal_paired_removedStable_le_smallAlpha_scale {α ε : ℝ}
    (hα : α ∈ Ioo 0 2) (_hε : 0 < ε) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, ∀ (i j : Fin n) (E η : ℝ), 0 < η →
      (n : ℝ)^(-(1/2 : ℝ)) ≤ η →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law n)) ≤ ε⁻¹ →
      let v := (n : ℝ)^(-4*removalComparisonExponent p)
      (coupledUpperPairs law n).real {x | v ≤ ‖activeRemovedCavitySum p x ∅ i E η-
        activeStableCavitySum p x ∅ i E η‖} ≤ (1+Real.sqrt ε⁻¹)*v := by
  obtain ⟨n₀,h₀⟩ := measureReal_removed_stable_cavity_difference_lt hα p law
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  intro i j E η hη hHeight hSecond v
  have hnpos : 0 < n := Nat.succ_le_iff.mp hn₁
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hInv : (n : ℝ)⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hnpos) (by norm_num)).trans hHeight
  have hPert := h₀ n hn hnpos i j E η hInv
  have hMom := integral_norm_diagonalResolvent_le_sqrt_second (removedLawAtCutoff p law n) j E η hη hSecond
  simp_rw [activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne',
    activeStableCavitySum_empty_eq _ _ _ _ _ hη.ne']
  exact hPert.le.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add_right hMom 1) (Real.rpow_nonneg hnreal.le _))


/-- The removed diagonal, pure-stable diagonal, and full Schur denominators
at a single pivot in the original coupled array. -/
def singleCavityDenominators {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (x : UpperIndex n → ℝ × ℝ) : ℂ × ℂ × ℂ :=
  let S := activeRemovedCavitySum p x ∅ i E η
  let Z := activeStableCavitySum p x ∅ i E η
  let T := activePivotError (removedFromPairs p x) ∅ i E η
  (cavityDenominator E η S, cavityDenominator E η Z, cavityDenominator E η (S-T))

theorem measurable_singleCavityDenominators {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : η ≠ 0) : Measurable (singleCavityDenominators p i E η) := by
  have hf : Measurable (cavityDenominator E η) := by unfold cavityDenominator; fun_prop
  have hS := measurable_activeRemovedCavitySum p ∅ i E η hη
  have hZ := measurable_activeStableCavitySum p ∅ i E η hη
  have hT := measurable_paired_activePivotError p ∅ i E η hη
  exact (hf.comp hS).prodMk ((hf.comp hZ).prodMk (hf.comp (hS.sub hT)))

theorem singleCavityDenominators_re_ge {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (x : UpperIndex n → ℝ × ℝ) :
    let d := singleCavityDenominators p i E η x
    η ≤ d.1.re ∧ η ≤ d.2.1.re ∧ η ≤ d.2.2.re :=
  mem_cavityDenominatorsGood_of_height p x ∅ i E η η hη le_rfl

end LevyProbe
