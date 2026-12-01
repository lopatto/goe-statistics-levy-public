module

public import Local.BulkMinorPowerMean
public import Local.WeightedRowFluctuation
public import Limiting.SectorGeometry
import Mathlib.Analysis.Convex.Integral

/-! Sector membership, integrability and Gaussian fluctuations of the actual scalar input. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- Outside-pivot coordinates in the original entry coupling. -/
abbrev PairedMinorEntries {n : ℕ} (i : Fin n) := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ × ℝ

/-- The scalar input in the stable row identity when exactly the pivot is removed. -/
def bulkScalarInput {α : ℝ} (p : Cutoffs α) {n : ℕ} (i : Fin n) (E η : ℝ)
    (m : PairedMinorEntries i) (g : ActiveSites (insert i ∅) → ℝ) : ℂ :=
  stableRowLaplaceInput α (stableScale α) n (conditionalMinorRotatedDiagonal p ∅ i E η m) g

/-- Average of the minor's rotated diagonal powers, with no Gaussian weights. -/
def bulkMinorPowerAverage {α : ℝ} (p : Cutoffs α) {n : ℕ} (i : Fin n) (E η r : ℝ)
    (m : PairedMinorEntries i) : ℂ :=
  (∑ j, (conditionalMinorRotatedDiagonal p ∅ i E η m j)^(r : ℂ))/(n : ℂ)

theorem norm_bulkMinor_diagonalPower_le {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r)
    (m : PairedMinorEntries i) (j : ActiveSites (insert i ∅)) :
    ‖(conditionalMinorRotatedDiagonal p ∅ i E η m j)^(r : ℂ)‖ ≤ η^(-r) := by
  simpa only [shiftedPower, conditionalMinorRotatedDiagonal, Complex.ofReal_zero, add_zero] using
    norm_shiftedPower_diagonal_le
      (zeroSites (paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (m a))) (insert i ∅))
      j E η r hη hr

private theorem measurable_bulkMinor_diagonalPower {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (j : ActiveSites (insert i ∅)) :
    Measurable (fun m : PairedMinorEntries i => (conditionalMinorRotatedDiagonal p ∅ i E η m j)^(r : ℂ)) := by
  let f (m : PairedMinorEntries i) :=
    zeroSites (paddedCavityMinor i (fun a => removalEntryValue p.toRemovalCutoff n (m a))) (insert i ∅)
  have hMeas : Measurable (fun m : PairedMinorEntries i => fun a => removalEntryValue p.toRemovalCutoff n (m a)) :=
    Measurable.of_eval fun a => (measurable_removalEntryValue p.toRemovalCutoff n).comp (measurable_pi_apply a)
  have hf : Measurable f :=
    (measurable_zeroSites (insert i ∅)).comp ((measurable_paddedCavityMinor i).comp hMeas)
  have h := (continuous_shiftedPower_diagonal j.val E η r 0 hη le_rfl).measurable.comp hf
  simpa only [Function.comp_def, f, shiftedPower, conditionalMinorRotatedDiagonal,
    Complex.ofReal_zero, add_zero] using h

theorem measurable_bulkMinorPowerAverage {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) : Measurable (bulkMinorPowerAverage p i E η r) := by
  unfold bulkMinorPowerAverage
  exact (Finset.measurable_fun_sum _ fun j _ => measurable_bulkMinor_diagonalPower p i E η r hη j).div_const _

theorem integrable_bulkMinorPowerAverage {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (Q : Measure (PairedMinorEntries i)) [IsFiniteMeasure Q]
    (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) : Integrable (bulkMinorPowerAverage p i E η r) Q := by
  unfold bulkMinorPowerAverage
  refine (integrable_finsetSum _ (fun j _ => ?_)).div_const _
  refine (integrable_const (η^(-r))).mono' ?_ (ae_of_all _ fun m => ?_)
  · exact (measurable_bulkMinor_diagonalPower p i E η r hη j).aestronglyMeasurable
  · exact norm_bulkMinor_diagonalPower_le p i E η r hη hr m j

theorem bulkMinorPowerAverage_activeRowSplit {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperIndex n → ℝ × ℝ) (i : Fin n) (E η r : ℝ) :
    bulkMinorPowerAverage p i E η r (activeRowSplit ∅ i x).2 =
      minorDiagonalPowerAverage (removedFromPairs p.toRemovalCutoff x) i E η r := by
  unfold bulkMinorPowerAverage minorDiagonalPowerAverage
  simp_rw [conditionalMinorRotatedDiagonal_activeRowSplit, shiftedPower, Complex.ofReal_zero, add_zero]
  rfl

private theorem sector_real_smul {r a : ℝ} {z : ℂ} (ha : 0 ≤ a) (hz : sector r z) :
    sector r ((a : ℂ)*z) := by
  obtain ⟨s,θ,hs,hθ,rfl⟩ := hz
  exact ⟨a*s, θ, mul_nonneg ha hs, hθ, by rw [Complex.ofReal_mul,mul_assoc]⟩

private theorem sector_finset_sum {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {J : Type*} {s : Finset J} {w : J → ℂ}
    (h : ∀ j ∈ s, sector r (w j)) : sector r (∑ j ∈ s, w j) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.sum_empty]
      exact ⟨0,0,le_rfl, by simp; positivity, by simp⟩
  | @insert j s hj ih =>
      intro h
      rw [Finset.sum_insert hj]
      have hw := (sector_iff_abs_im_le hr hr₁ _).mp (h j (Finset.mem_insert_self _ _))
      have hs := (sector_iff_abs_im_le hr hr₁ _).mp (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))
      apply (sector_iff_abs_im_le hr hr₁ _).mpr
      simp only [Complex.add_re, Complex.add_im]
      refine ⟨add_nonneg hw.1 hs.1, (abs_add_le _ _).trans ?_⟩
      rw [mul_add]
      exact add_le_add hw.2 hs.2

theorem sector_bulkScalarInput {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) (m : PairedMinorEntries i)
    (g : ActiveSites (insert i ∅) → ℝ) :
    sector (α/2) (bulkScalarInput p i E η m g) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < α/2 := half_pos hα.1
  have hp₁ : α/2 < 1 := by linarith [hα.2]
  have hc : 0 < (∫ x : ℝ, |x|^α ∂gaussianReal 0 1) := by
    rw [integral_abs_rpow_standardGaussian_eq hα.1]
    exact div_pos (Real.Gamma_pos_of_pos hα.1)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos hp))
  unfold bulkScalarInput
  rw [stableRowLaplaceInput_eq_gaussian_average hα hn, ← Complex.ofReal_inv]
  refine sector_real_smul (by positivity) (sector_finset_sum hp hp₁ ?_)
  intro j _
  rw [mul_comm]
  exact sector_real_smul (Real.rpow_nonneg (abs_nonneg _) _)
    (sectorInterior_sector hp.le hp₁.le (sectorInterior_cpow_pos hp hp₁
      (re_conditionalMinorRotatedDiagonal_pos p ∅ i E η hη m j)))

theorem sector_bulkDiagonalPowerMean {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 < r) (hr₁ : r < 1) :
    sector r (bulkDiagonalPowerMean p law i E η r) := by
  apply (convex_sector hr hr₁).integral_mem (isClosed_sector hr hr₁)
  · exact ae_of_all _ fun x => by
      have h : 0 < (-Complex.I*diagonalResolvent x i E η).re := by
        rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
        exact diagonalResolvent_im_pos x i E η hη
      simpa only [mem_ofPred_eq, shiftedPower, Complex.ofReal_zero, add_zero] using
        sectorInterior_sector hr.le hr₁.le (sectorInterior_cpow_pos hr hr₁ h)
  · refine (integrable_const (η^(-r))).mono'
      (continuous_shiftedPower_diagonal i E η r 0 hη le_rfl).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => norm_shiftedPower_diagonal_le x i E η r hη hr.le


theorem measurable_bulkScalarInput {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    Measurable (fun v : PairedMinorEntries i × (ActiveSites (insert i ∅) → ℝ) =>
      bulkScalarInput p i E η v.1 v.2) := by
  let J := ActiveSites (insert i ∅)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hA (j : J) : Measurable (fun v : PairedMinorEntries i × (J → ℝ) =>
      (conditionalMinorRotatedDiagonal p ∅ i E η v.1 j)^((α/2 : ℝ) : ℂ)) :=
    (measurable_bulkMinor_diagonalPower p i E η (α/2) hη j).comp measurable_fst
  have hG (j : J) : Measurable (fun v : PairedMinorEntries i × (J → ℝ) => ((|v.2 j|^α : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hα.1.le).comp continuous_abs)).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd)
  unfold bulkScalarInput
  simp_rw [stableRowLaplaceInput_eq_gaussian_average hα hn]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => (hA j).mul (hG j))

theorem integrable_bulkScalarInput {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α) {n : ℕ}
    (i : Fin n) (Q : Measure (PairedMinorEntries i)) [IsFiniteMeasure Q]
    (E η : ℝ) (hη : 0 < η) :
    Integrable (fun v : PairedMinorEntries i × (ActiveSites (insert i ∅) → ℝ) =>
      bulkScalarInput p i E η v.1 v.2) (Q.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  let J := ActiveSites (insert i ∅)
  let M := PairedMinorEntries i
  let μ := gaussianReal 0 1
  let G := Measure.pi fun _ : J => μ
  let c := ∫ x : ℝ, |x|^α ∂μ
  let γ : ℂ := (((n : ℝ)*c : ℝ) : ℂ)⁻¹
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hr : 0 < α/2 := half_pos hα.1
  have hc : 0 < c := by
    change 0 < ∫ x : ℝ, |x|^α ∂gaussianReal 0 1
    rw [integral_abs_rpow_standardGaussian_eq hα.1]
    exact div_pos (Real.Gamma_pos_of_pos hα.1)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos hr))
  have hInt : Integrable (fun x : ℝ => |x|^α) μ := Integrable.of_integral_ne_zero hc.ne'
  have hJ (j : J) : Integrable (fun g : J → ℝ => |g j|^α) G :=
    integrable_comp_eval (μ := fun _ : J => μ) hInt
  let B (v : M × (J → ℝ)) := ‖γ‖*(η^(-(α/2))*∑ j, |v.2 j|^α)
  have hB : Integrable B (Q.prod G) := by
    unfold B
    exact ((integrable_finsetSum _ fun j _ => (hJ j).comp_snd Q).const_mul _).const_mul _
  change Integrable (fun v : M × (J → ℝ) => bulkScalarInput p i E η v.1 v.2) (Q.prod G)
  refine hB.mono' (measurable_bulkScalarInput hα p i E η hη).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  unfold bulkScalarInput
  rw [stableRowLaplaceInput_eq_gaussian_average hα hn,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg γ)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (norm_bulkMinor_diagonalPower_le p i E η _ hη hr.le v.1 j)
    (Real.rpow_nonneg (abs_nonneg _) _)

end LevyProbe
