module

public import Local.CavityHeavyTail
public import Local.Exchangeability
public import EntryLaw.RemovalRowError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Stable substitution for the actual diagonal cavity sum. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators

namespace LevyProbe

/-- `sdiff`: the removed array built from its original coupled stable and noise entries. -/
def removedFromPairs {α : ℝ} (p : RemovalCutoff α) {n : ℕ} (x : UpperIndex n → ℝ × ℝ) :
    UpperEntries n :=
  fun a => removalEntryValue p n (x a)

theorem measurable_removedFromPairs {α : ℝ} (p : RemovalCutoff α) (n : ℕ) :
    Measurable (removedFromPairs p (n := n)) :=
  Measurable.of_eval fun a => (measurable_removalEntryValue p n).comp (measurable_pi_apply a)

/-- `sitisi`: keep the true removal minor and substitute the stable components of the row. -/
def stableDiagonalCavitySum {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η : ℝ) : ℂ :=
  ∑ j : {j : Fin n // j ≠ i}, (stableEntryValue α n (x (rowUpperIndex i j)))^2 •
    minorResolvent (removedFromPairs p x) i E η j j

private theorem sum_norm_minorResolvent_diagonal_le {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∑ j : {j : Fin n // j ≠ i}, ‖minorResolvent x i E η j j‖) ≤
      (∑ j : Fin n, ‖diagonalResolvent x j E η‖) + 1/η := by
  calc
    _ ≤ ∑ j : {j : Fin n // j ≠ i}, (‖diagonalResolvent x j E η‖ +
        ‖diagonalResolvent x j E η - minorResolvent x i E η j j‖) := by
      apply Finset.sum_le_sum
      intro j _
      let R := diagonalResolvent x j E η
      let M := minorResolvent x i E η j j
      have h := norm_sub_le R (R-M)
      simpa only [sub_sub_cancel] using h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (sum_norm_diagonal_minor_difference_le x i E η hη)
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      exact le_add_of_nonneg_left (norm_nonneg _)

private def removalMinorCoefficients {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ) (j : Fin n) : ℂ :=
  if j = i then 0 else diagonalResolvent
    (paddedCavityMinor i (fun a => removalEntryValue p n (m a))) j E η

private theorem measurable_removalMinorCoefficients {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) : Measurable (removalMinorCoefficients p i E η) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · simp [removalMinorCoefficients, hj]
  · have hRows : Measurable (fun m : {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ =>
        fun a => removalEntryValue p n (m a)) :=
      Measurable.of_eval fun a => (measurable_removalEntryValue p n).comp (measurable_pi_apply a)
    simpa only [removalMinorCoefficients, ite_eq_right hj, diagonalResolvent, Function.comp_def] using
      (continuous_resolventEntry j j E η hη.ne').measurable.comp
        ((measurable_paddedCavityMinor i).comp hRows)

private theorem removalMinorCoefficients_active {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (x : UpperIndex n → ℝ × ℝ)
    (j : {a : Fin n // a ≠ i}) :
    removalMinorCoefficients p i E η (fun a => x a) j =
      minorResolvent (removedFromPairs p x) i E η j j := by
  have hpad := paddedCavityMinor_cavitySplit i (removedFromPairs p x)
  change paddedCavityMinor i (fun a => removalEntryValue p n (x a)) =
    zeroSites (removedFromPairs p x) {i} at hpad
  simp only [removalMinorCoefficients, ite_eq_right j.property, hpad, diagonalResolvent,
    minorResolvent_apply_eq_padded _ _ _ _ E η hη.ne']

private theorem sum_removalMinorCoefficients_eq {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (x : UpperIndex n → ℝ × ℝ) :
    (∑ j, ‖removalMinorCoefficients p i E η (fun a => x a) j‖) =
      ∑ j : {j : Fin n // j ≠ i}, ‖minorResolvent (removedFromPairs p x) i E η j j‖ := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [removalMinorCoefficients, ite_true, norm_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [removalMinorCoefficients, ite_eq_right j.property] using
    congrArg (fun z : ℂ => ‖z‖) (removalMinorCoefficients_active p i E η hη x j)

private theorem removalCavity_difference_eq {α : ℝ} (p : RemovalCutoff α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (x : UpperIndex n → ℝ × ℝ) :
    (∑ j, (((stableEntryValue α n (x (rowUpperIndex i j)))^2 -
      (removalEntryValue p n (x (rowUpperIndex i j)))^2 : ℝ) : ℂ) *
        removalMinorCoefficients p i E η (fun a => x a) j) =
      stableDiagonalCavitySum p x i E η - diagonalCavitySum (removedFromPairs p x) i E η := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [removalMinorCoefficients, ite_true, mul_zero, zero_add]
  unfold stableDiagonalCavitySum diagonalCavitySum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd := removalMinorCoefficients_active p i E η hη x j
  simp only [removalMinorCoefficients, ite_eq_right j.property] at hd ⊢
  rw [hd]
  have he : symmetricFill (removedFromPairs p x) i j = removalEntryValue p n (x (rowUpperIndex i j)) := rfl
  rw [he, Complex.ofReal_sub, sub_mul]
  rfl

private theorem integral_norm_removedDiagonal_eq {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (i j : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∫ x, ‖diagonalResolvent x i E η‖ ∂(removedLawAtCutoff p law n)) =
      ∫ x, ‖diagonalResolvent x j E η‖ ∂(removedLawAtCutoff p law n) := by
  rw [removedLawAtCutoff_eq_pi_map]
  let f := middlePart ((n : ℝ)^(-p.ν))
  have hf : Measurable f := by
    unfold f middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure ((scaledEntryLaw law n).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  exact integral_norm_diagonalResolvent_eq i j ((scaledEntryLaw law n).map f) E η hη

private theorem integral_sum_removedDiagonal_eq {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∫ x, ∑ k : Fin n, ‖diagonalResolvent x k E η‖ ∂(removedLawAtCutoff p law n)) =
      (n : ℝ) * ∫ x, ‖diagonalResolvent x j E η‖ ∂(removedLawAtCutoff p law n) := by
  have hInt (k : Fin n) : Integrable (fun x : UpperEntries n => ‖diagonalResolvent x k E η‖)
      (removedLawAtCutoff p law n) :=
    (integrable_const (1/η)).mono'
      (continuous_resolventEntry k k E η hη.ne').norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [norm_norm] using norm_diagonalResolvent_le_inv x k E η hη)
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  simp_rw [integral_norm_removedDiagonal_eq p law _ j E η hη]
  simp [nsmul_eq_mul]

/-- `sdiff`: combine the actual coupled-row bound with the resolvent minor
diagonal, including the size-independent bound after absorbing its spare power. -/
theorem measureReal_removed_stable_cavity_difference_lt {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ (i j : Fin n) (E η : ℝ), (n : ℝ)⁻¹ ≤ η →
      let θ := removalComparisonExponent p
      (coupledUpperPairs law n).real
        {x | (n : ℝ)^(-4*θ) ≤
          ‖diagonalCavitySum (removedFromPairs p x) i E η - stableDiagonalCavitySum p x i E η‖} <
        (n : ℝ)^(-4*θ) * (1 + ∫ x, ‖diagonalResolvent x j E η‖ ∂(removedLawAtCutoff p law n)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let θ := removalComparisonExponent p
  have hθ : 0 < θ := removalComparisonExponent_pos hα p
  obtain ⟨C, hC, hStable⟩ := measureReal_coupled_removed_stable_difference_of_minor_strong_le hα p law
  have hAsym : ∀ᶠ n : ℕ in atTop, 2*C < (n : ℝ)^(2*θ) :=
    ((tendsto_rpow_atTop (show 0 < 2*θ by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hAsym
  refine ⟨n₀, fun n hn hnpos i j E η hηN => ?_⟩
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hη : 0 < η := (inv_pos.mpr hN).trans_le hηN
  let P := coupledUpperPairs law n
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ
  let Q : Measure M := Measure.pi fun _ => law.joint
  let d := removalMinorCoefficients p i E η
  let F (m : M) := ∑ k, ‖d m k‖
  have hd : Measurable d := measurable_removalMinorCoefficients p i E η hη
  have hF : Measurable F :=
    Finset.measurable_fun_sum _ (fun k _ => ((measurable_pi_apply k).comp hd).norm)
  have hFI : Integrable F Q := by
    refine (integrable_const ((n : ℝ)/η)).mono' hF.aestronglyMeasurable (ae_of_all _ fun m => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F m from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      _ ≤ ∑ _k : Fin n, 1/η := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k = i
        · simp [d, removalMinorCoefficients, hk, hη.le]
        · simpa only [d, removalMinorCoefficients, ite_eq_right hk] using
            norm_diagonalResolvent_le_inv (paddedCavityMinor i (fun a => removalEntryValue p n (m a)))
              k E η hη
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  let minor (x : UpperIndex n → ℝ × ℝ) : M := fun a => x a
  have hMinor : MeasurePreserving minor P Q :=
    measurePreserving_snd.comp (measurePreserving_coupledUpperPairs_row_minor law i)
  have hIntM : (∫ m, F m ∂Q) = ∫ x, F (minor x) ∂P := by
    rw [← integral_map hMinor.measurable.aemeasurable hF.aestronglyMeasurable, hMinor.map_eq]
  let g (y : UpperEntries n) := ∑ k : Fin n, ‖diagonalResolvent y k E η‖
  have hg : Measurable g := Finset.measurable_fun_sum _
    (fun k _ => (continuous_resolventEntry k k E η hη.ne').norm.measurable)
  have hGI : Integrable g (removedLawAtCutoff p law n) := by
    refine (integrable_const ((n : ℝ)/η)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g x from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      _ ≤ ∑ _k : Fin n, 1/η := Finset.sum_le_sum (fun k _ => norm_diagonalResolvent_le_inv x k E η hη)
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hxMap : MeasurePreserving (removedFromPairs p (n := n)) P (removedLawAtCutoff p law n) :=
    ⟨measurable_removedFromPairs p n, map_coupledUpperPairs_removed p law n⟩
  have hGIP : Integrable (fun x => g (removedFromPairs p x)) P :=
    hxMap.integrable_comp_of_integrable hGI
  let A := ∫ x, ‖diagonalResolvent x j E η‖ ∂(removedLawAtCutoff p law n)
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hCoefficientMean : (∫ m, F m ∂Q) ≤ (n : ℝ)*A+1/η := by
    rw [hIntM]
    have hFI' : Integrable (fun x => F (minor x)) P := hMinor.integrable_comp_of_integrable hFI
    calc
      _ ≤ ∫ x, g (removedFromPairs p x) + 1/η ∂P := by
        apply integral_mono hFI' (hGIP.add (integrable_const _))
        intro x
        dsimp only [F, minor, d]
        rw [sum_removalMinorCoefficients_eq p i E η hη x]
        exact sum_norm_minorResolvent_diagonal_le _ i E η hη
      _ = (∫ y, g y ∂(removedLawAtCutoff p law n)) + 1/η := by
        rw [integral_add hGIP (integrable_const _), ← integral_map
          hxMap.measurable.aemeasurable hg.aestronglyMeasurable, hxMap.map_eq]
        simp
      _ = _ := by rw [integral_sum_removedDiagonal_eq p law j E η hη]
  have hMean : 1 + (∫ m, F m ∂Q)/(n : ℝ) ≤ 2*(1+A) := by
    have hv : (1/η)/(n : ℝ) ≤ 1 := by
      rw [one_div, div_le_one hN]
      exact (inv_le_iff_one_le_mul₀ hη).2 (by
        have hh := mul_le_mul_of_nonneg_left hηN hN.le
        rwa [mul_inv_cancel₀ hN.ne'] at hh)
    have hu := div_le_div_of_nonneg_right hCoefficientMean hN.le
    rw [add_div, mul_div_cancel_left₀ _ hN.ne'] at hu
    linarith only [hv,hu,hA]
  have hS := hStable n hnpos i d hd hFI
  let event := {x : UpperIndex n → ℝ × ℝ | (n : ℝ)^(-4*θ) ≤
    ‖diagonalCavitySum (removedFromPairs p x) i E η - stableDiagonalCavitySum p x i E η‖}
  have hProb : P.real event ≤ C*(n : ℝ)^(-6*θ)*(1 + (∫ m, F m ∂Q)/(n : ℝ)) := by
    refine (measureReal_mono ?_).trans hS
    intro x hx
    simp only [Set.mem_ofPred_eq, d] at *
    rw [removalCavity_difference_eq p i E η hη x, norm_sub_rev]
    exact hx
  change P.real event < _
  refine (hProb.trans (mul_le_mul_of_nonneg_left hMean (by positivity))).trans_lt ?_
  have hCpow : 2*C*(n : ℝ)^(-6*θ) < (n : ℝ)^(-4*θ) := by
    calc
      _ < (n : ℝ)^(2*θ) * (n : ℝ)^(-6*θ) :=
        mul_lt_mul_of_pos_right (hn₀ n hn) (Real.rpow_pos_of_pos hN _)
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have hA' : 0 < 1+A := by positivity
  calc
    C*(n : ℝ)^(-6*θ)*(2*(1+A)) = (2*C*(n : ℝ)^(-6*θ))*(1+A) := by ring
    _ < _ := mul_lt_mul_of_pos_right hCpow hA'

end LevyProbe
