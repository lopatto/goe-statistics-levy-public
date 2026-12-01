module

public import EntryLaw.RemovalError
public import EntryLaw.CoupledPairs

/-! The stable replacement error for an independently sampled row. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem quarter_stable_bad_decay {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      law.joint.real {x | (n : ℝ)^(1/4 : ℝ) ≤ |stableEntryValue α n x|} ≤
        C / (n : ℝ) * (n : ℝ)^(-10 * removalComparisonExponent p) := by
  obtain ⟨C, hC, hTail⟩ := stableEntryValue_real_abs_ge_le hα law
  refine ⟨C, hC, fun n hn => ?_⟩
  let R := (n : ℝ)^(1/4 : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (hTail n hn R (Real.rpow_pos_of_pos hn' _)).trans ?_
  have hPow : R^α = (n : ℝ)^(α/4) := by
    dsimp only [R]
    rw [← Real.rpow_mul hn'.le]
    congr 1
    ring
  rw [hPow, ← div_div, div_eq_mul_inv (C / (n : ℝ)), ← Real.rpow_neg hn'.le]
  have hθ : 10 * removalComparisonExponent p ≤ α/4 := (removalComparisonExponent_bounds p).2.2
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_)
    (div_nonneg hC.le hn'.le)
  linarith

universe u

/-- The fixed-minor row estimate of `sdiff` with the actual coupled entries. -/
theorem measureReal_coupled_row_removed_stable_difference_strong_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ {ι : Type u} [Fintype ι],
      Fintype.card ι ≤ N → ∀ (d : ι → ℂ),
      let θ := removalComparisonExponent p
      (Measure.pi (fun _ : ι => law.joint)).real
        {r | (N : ℝ)^(-4*θ) ≤ ‖∑ j, (((stableEntryValue α N (r j))^2 -
          (removalEntryValue p N (r j))^2 : ℝ) : ℂ) * d j‖} ≤
        C * (N : ℝ)^(-6*θ) * (1 + (∑ j, ‖d j‖) / (N : ℝ)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  obtain ⟨Cs, hCs, hCsB⟩ := integral_coupled_removal_sq_difference_decay hα p law
  obtain ⟨Cb, hCb, hCbB⟩ := quarter_stable_bad_decay hα p law
  refine ⟨Cs+Cb, add_pos hCs hCb, ?_⟩
  intro N hN ι inst hCard d
  let θ := removalComparisonExponent p
  let P := Measure.pi (fun _ : ι => law.joint)
  let R := (N : ℝ)^(1/4 : ℝ)
  let t := (N : ℝ)^(-4*θ)
  let v := (N : ℝ)^(-6*θ)
  let S : Set (ℝ × ℝ) := {x | |stableEntryValue α N x| < R}
  let e := S.indicator (fun x => |(stableEntryValue α N x)^2 - (removalEntryValue p N x)^2|)
  let Bad (j : ι) : Set (ι → ℝ × ℝ) := {r | R ≤ |stableEntryValue α N (r j)|}
  let F (r : ι → ℝ × ℝ) := ∑ j, e (r j) * ‖d j‖
  let Q (r : ι → ℝ × ℝ) : ℂ := ∑ j,
    (((stableEntryValue α N (r j))^2 - (removalEntryValue p N (r j))^2 : ℝ) : ℂ) * d j
  change P.real {r | t ≤ ‖Q r‖} ≤ (Cs+Cb) * v * (1 + (∑ j, ‖d j‖)/(N : ℝ))
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN₁ : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have ht : 0 < t := Real.rpow_pos_of_pos hNreal _
  have hθ : 0 < θ := removalComparisonExponent_pos hα p
  obtain ⟨heI, heB⟩ := hCsB N hN
  have hEval (j : ι) : MeasurePreserving (Function.eval j) P law.joint := measurePreserving_eval _ j
  have he₀ (x : ℝ × ℝ) : 0 ≤ e x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hFE (j : ι) : Integrable (fun r : ι → ℝ × ℝ => e (r j) * ‖d j‖) P := by
    have hI : Integrable e (P.map (Function.eval j)) := by
      rw [(hEval j).map_eq]
      exact heI
    exact ((integrable_map_measure hI.aestronglyMeasurable
      (hEval j).measurable.aemeasurable).mp hI).mul_const _
  have hFi : Integrable F P := integrable_finsetSum _ fun j _ => hFE j
  have hFI : (∫ r, F r ∂P) ≤ Cs / (N : ℝ) * (N : ℝ)^(-10*θ) * ∑ j, ‖d j‖ := by
    dsimp only [F]
    rw [integral_finsetSum _ (fun j _ => hFE j), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [integral_mul_const]
    have hE : (∫ r : ι → ℝ × ℝ, e (r j) ∂P) = ∫ x, e x ∂law.joint := by
      rw [← integral_map (hEval j).measurable.aemeasurable, (hEval j).map_eq]
      rw [(hEval j).map_eq]
      exact heI.aestronglyMeasurable
    rw [hE]
    exact mul_le_mul_of_nonneg_right heB (norm_nonneg _)
  have hBad : P.real (⋃ j, Bad j) ≤ Cb * (N : ℝ)^(-10*θ) := by
    have hB (j : ι) : P.real (Bad j) ≤ Cb / (N : ℝ) * (N : ℝ)^(-10*θ) := by
      have hS : MeasurableSet {x : ℝ × ℝ | R ≤ |stableEntryValue α N x|} :=
        measurableSet_le measurable_const (by fun_prop)
      change P.real ((Function.eval j) ⁻¹' {x : ℝ × ℝ | R ≤ |stableEntryValue α N x|}) ≤ _
      rw [← map_measureReal_apply (hEval j).measurable hS, (hEval j).map_eq]
      exact hCbB N hN
    calc
      _ ≤ ∑ j, P.real (Bad j) := measureReal_iUnion_fintype_le Bad
      _ ≤ ∑ _j : ι, Cb / (N : ℝ) * (N : ℝ)^(-10*θ) := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card ι : ℝ) * (Cb / (N : ℝ) * (N : ℝ)^(-10*θ)) := by simp
      _ ≤ (N : ℝ) * (Cb / (N : ℝ) * (N : ℝ)^(-10*θ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (by positivity)
      _ = _ := by field_simp
  have hSubset : {r | t ≤ ‖Q r‖} ⊆ (⋃ j, Bad j) ∪ {r | t ≤ F r} := by
    intro r hr
    by_cases hb : r ∈ ⋃ j, Bad j
    · exact Or.inl hb
    · apply Or.inr
      have hG (j : ι) : r j ∈ S := by
        change |stableEntryValue α N (r j)| < R
        apply lt_of_not_ge
        intro h
        exact hb (mem_iUnion.2 ⟨j, h⟩)
      change t ≤ F r
      calc
        _ ≤ ‖Q r‖ := hr
        _ ≤ ∑ j, ‖((((stableEntryValue α N (r j))^2 -
          (removalEntryValue p N (r j))^2 : ℝ) : ℂ) * d j)‖ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, indicator_of_mem (hG j)]
  have hFn : 0 ≤ᵐ[P] F := ae_of_all _ fun r =>
    Finset.sum_nonneg fun j _ => mul_nonneg (he₀ (r j)) (norm_nonneg _)
  have hFtail : P.real {r | t ≤ F r} ≤ Cs * (N : ℝ)^(-6*θ) * ((∑ j, ‖d j‖)/(N : ℝ)) := by
    have hM := mul_meas_ge_le_integral_of_nonneg hFn hFi t
    have hDiv : P.real {r | t ≤ F r} ≤
        (Cs / (N : ℝ) * (N : ℝ)^(-10*θ) * ∑ j, ‖d j‖) / t := by
      exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm t] using hM.trans hFI)
    refine hDiv.trans_eq ?_
    have hPow : (N : ℝ)^(-10*θ) / t = (N : ℝ)^(-6*θ) := by
      dsimp only [t]
      rw [← Real.rpow_sub hNreal]
      congr 1
      ring
    calc
      _ = Cs * ((N : ℝ)^(-10*θ) / t) * ((∑ j, ‖d j‖)/(N : ℝ)) := by ring
      _ = _ := by rw [hPow]
  have hP₁ : (N : ℝ)^(-10*θ) ≤ v :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hv : 0 ≤ v := Real.rpow_nonneg hNreal.le _
  have hD : 0 ≤ (∑ j, ‖d j‖) / (N : ℝ) := by positivity
  calc
    _ ≤ P.real ((⋃ j, Bad j) ∪ {r | t ≤ F r}) := measureReal_mono hSubset
    _ ≤ P.real (⋃ j, Bad j) + P.real {r | t ≤ F r} := measureReal_union_le _ _
    _ ≤ _ := add_le_add hBad hFtail
    _ ≤ Cb*v + Cs*v*((∑ j, ‖d j‖)/(N : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hP₁ hCb.le) (le_refl _)
    _ ≤ _ := by nlinarith [mul_nonneg hCb.le (mul_nonneg hv hD), mul_nonneg hCs.le hv]


/-- `sdiff`: average the fixed-row bound over its independent active minor.
The function of the minor may be a resolvent diagonal with zeros at excluded sites. -/
theorem measureReal_coupled_removed_stable_difference_of_minor_strong_le {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ i : Fin N,
      ∀ d : ({k : UpperIndex N // ¬ IncidentTo i k} → ℝ × ℝ) → Fin N → ℂ,
      Measurable d →
      Integrable (fun m => ∑ j, ‖d m j‖) (Measure.pi fun _ => law.joint) →
      let θ := removalComparisonExponent p
      (coupledUpperPairs law N).real
        {x | (N : ℝ)^(-4*θ) ≤ ‖∑ j,
          (((stableEntryValue α N (x (rowUpperIndex i j)))^2 -
            (removalEntryValue p N (x (rowUpperIndex i j)))^2 : ℝ) : ℂ) *
              d (fun k => x k.1) j‖} ≤
        C * (N : ℝ)^(-6*θ) *
          (1 + (∫ m, ∑ j, ‖d m j‖ ∂Measure.pi (fun _ => law.joint)) / (N : ℝ)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  obtain ⟨C, hC, hRow⟩ := measureReal_coupled_row_removed_stable_difference_strong_le hα p law
  refine ⟨C, hC, ?_⟩
  intro N hN i d hd hdI
  let Minor := {k : UpperIndex N // ¬ IncidentTo i k} → ℝ × ℝ
  let P := Measure.pi (fun _ : Fin N => law.joint)
  let M : Measure Minor := Measure.pi (fun _ : {k : UpperIndex N // ¬ IncidentTo i k} => law.joint)
  let t := (N : ℝ)^(-4 * removalComparisonExponent p)
  let v := (N : ℝ)^(-6 * removalComparisonExponent p)
  let e (x : (Fin N → ℝ × ℝ) × Minor) : ℂ :=
    ∑ j, (((stableEntryValue α N (x.1 j))^2 - (removalEntryValue p N (x.1 j))^2 : ℝ) : ℂ) *
      d x.2 j
  let S : Set ((Fin N → ℝ × ℝ) × Minor) := {x | t ≤ ‖e x‖}
  let F (m : Minor) := ∑ j, ‖d m j‖
  have hS : MeasurableSet S := by
    have hD (j : Fin N) : Measurable (fun m : Minor => d m j) := (measurable_pi_apply j).comp hd
    apply measurableSet_le measurable_const
    unfold e
    fun_prop
  let f (x : UpperIndex N → ℝ × ℝ) :=
    ((fun j : Fin N => x (rowUpperIndex i j)), (fun k : {k : UpperIndex N // ¬ IncidentTo i k} => x k.1))
  have hSplit : MeasurePreserving f (coupledUpperPairs law N) (P.prod M) :=
    measurePreserving_coupledUpperPairs_row_minor law i
  change (coupledUpperPairs law N).real (f ⁻¹' S) ≤ C * v * (1 + (∫ m, F m ∂M)/(N : ℝ))
  rw [← map_measureReal_apply hSplit.measurable hS, hSplit.map_eq]
  let sectionMass (m : Minor) := P.real ((fun r => (r,m)) ⁻¹' S)
  have hSectionM : Measurable sectionMass := (measurable_measure_prodMk_right hS).ennreal_toReal
  have hSectionI : Integrable sectionMass M :=
    (integrable_const 1).mono' hSectionM.aestronglyMeasurable (ae_of_all _ fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sectionMass m from measureReal_nonneg)]
      exact measureReal_le_one)
  have hEq : (P.prod M).real S = ∫ m, sectionMass m ∂M := by
    rw [Measure.real, Measure.prod_apply_symm hS]
    exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  have hBound (m : Minor) : sectionMass m ≤ C * v * (1 + F m / (N : ℝ)) := by
    exact hRow N hN (by simp) (d m)
  have hF : Integrable F M := hdI
  have hFI : Integrable (fun m => 1 + F m / (N : ℝ)) M :=
    (integrable_const 1).add (hF.div_const _)
  rw [hEq]
  refine (integral_mono hSectionI (hFI.const_mul _) hBound).trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const 1) (hF.div_const _), integral_const, integral_div]
  simp


private theorem removalRowError_power_le {α : ℝ} (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α)
    {N : ℕ} (hN : 0 < N) :
    (N : ℝ)^(-6 * removalComparisonExponent p) ≤ (N : ℝ)^(-4 * removalComparisonExponent p) :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN)
    (by linarith [removalComparisonExponent_pos hα p])

/-- The fixed-row bound at the exponent stated in the manuscript. -/
theorem measureReal_coupled_row_removed_stable_difference_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ {ι : Type u} [Fintype ι],
      Fintype.card ι ≤ N → ∀ (d : ι → ℂ),
      let θ := removalComparisonExponent p
      (Measure.pi (fun _ : ι => law.joint)).real
        {r | (N : ℝ)^(-4*θ) ≤ ‖∑ j, (((stableEntryValue α N (r j))^2 -
          (removalEntryValue p N (r j))^2 : ℝ) : ℂ) * d j‖} ≤
        C * (N : ℝ)^(-4*θ) * (1 + (∑ j, ‖d j‖) / (N : ℝ)) := by
  obtain ⟨C, hC, hTail⟩ := measureReal_coupled_row_removed_stable_difference_strong_le hα p law
  refine ⟨C, hC, ?_⟩
  intro N hN ι inst hCard d
  exact (hTail N hN hCard d).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (removalRowError_power_le hα p hN) hC.le) (by positivity))

/-- The averaged row bound at the exponent stated in the manuscript. -/
theorem measureReal_coupled_removed_stable_difference_of_minor_le {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ i : Fin N,
      ∀ d : ({k : UpperIndex N // ¬ IncidentTo i k} → ℝ × ℝ) → Fin N → ℂ,
      Measurable d →
      Integrable (fun m => ∑ j, ‖d m j‖) (Measure.pi fun _ => law.joint) →
      let θ := removalComparisonExponent p
      (coupledUpperPairs law N).real
        {x | (N : ℝ)^(-4*θ) ≤ ‖∑ j,
          (((stableEntryValue α N (x (rowUpperIndex i j)))^2 -
            (removalEntryValue p N (x (rowUpperIndex i j)))^2 : ℝ) : ℂ) *
              d (fun k => x k.1) j‖} ≤
        C * (N : ℝ)^(-4*θ) *
          (1 + (∫ m, ∑ j, ‖d m j‖ ∂Measure.pi (fun _ => law.joint)) / (N : ℝ)) := by
  obtain ⟨C, hC, hTail⟩ := measureReal_coupled_removed_stable_difference_of_minor_strong_le hα p law
  refine ⟨C, hC, ?_⟩
  intro N hN i d hd hI
  refine (hTail N hN i d hd hI).trans ?_
  have hMean : 0 ≤ ∫ m, ∑ j, ‖d m j‖ ∂Measure.pi (fun _ => law.joint) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (removalRowError_power_le hα p hN) hC.le) (by positivity)

end LevyProbe
