module

public import Local.PowerConcentration
public import Local.BulkStableRowMoment
public import Local.Exchangeability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Center the scalar stable-row fluctuation at the full diagonal power mean. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace LevyProbe

/-- `xy12`: mean of the rotated diagonal resolvent to a fixed real power. -/
def bulkDiagonalPowerMean {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) : ℂ :=
  ∫ x, shiftedPower r 0 (diagonalResolvent x i E η) ∂removedLaw p law n

/-- The sum of the rotated diagonal powers at the retained indices of a true minor. -/
def minorDiagonalPowerAverage {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η r : ℝ) : ℂ :=
  (∑ j : ActiveSites (insert i ∅), shiftedPower r 0 (diagonalResolvent (zeroSites x {i}) j E η))/(n : ℂ)

theorem norm_shiftedPower_diagonal_le {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) :
    ‖shiftedPower r 0 (diagonalResolvent x i E η)‖ ≤ η^(-r) := by
  rw [shiftedPower, Complex.ofReal_zero, add_zero, Complex.norm_cpow_real,
    norm_mul, norm_neg, Complex.norm_I, one_mul, Real.rpow_neg hη.le]
  rw [← Real.inv_rpow hη.le]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (by simpa only [one_div] using norm_diagonalResolvent_le_inv x i E η hη) hr

private theorem integrable_shiftedPower_diagonal {n : ℕ} (M : Measure (UpperEntries n))
    [IsFiniteMeasure M] (j : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) :
    Integrable (fun x => shiftedPower r 0 (diagonalResolvent x j E η)) M :=
  (integrable_const (η^(-r))).mono'
    (continuous_shiftedPower_diagonal j E η r 0 hη le_rfl).aestronglyMeasurable
    (ae_of_all _ fun x => norm_shiftedPower_diagonal_le x j E η r hη hr)

theorem integral_removedLawAtCutoff_shiftedPower_eq_avg {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) :
    (∫ x, shiftedPower r 0 (diagonalResolvent x i E η) ∂removedLawAtCutoff p law n) =
      ∫ x, shiftedPowerDiagonalAverage x E η r 0 ∂removedLawAtCutoff p law n := by
  let μ := law.joint.map (removalEntryValue p n)
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_removalEntryValue p n).aemeasurable).2 inferInstance
  let P := Measure.pi fun _ : UpperIndex n => μ
  have hP : removedLawAtCutoff p law n = P := by
    rw [removedLawAtCutoff_eq_pi_map]
    simp only [P, μ, map_removalEntryValue p law n]
  have hI (j : Fin n) := integrable_shiftedPower_diagonal P j E η r hη hr
  have hMean (j : Fin n) :
      (∫ x, shiftedPower r 0 (diagonalResolvent x j E η) ∂P) =
        ∫ x, shiftedPower r 0 (diagonalResolvent x i E η) ∂P := by
    let e := Equiv.swap i j
    let f (x : UpperEntries n) := shiftedPower r 0 (diagonalResolvent x i E η)
    have hMap := measurePreserving_permuteUpper e μ
    have hJ (x : UpperEntries n) : shiftedPower r 0 (diagonalResolvent x j E η) = f (permuteUpper e x) := by
      unfold f diagonalResolvent
      rw [resolventEntry_permuteUpper e _ _ _ E η hη.ne', Equiv.swap_apply_left]
    simp_rw [hJ]
    rw [← integral_map hMap.measurable.aemeasurable]
    · rw [hMap.map_eq]
    · rw [hMap.map_eq]
      exact (hI i).aestronglyMeasurable
  unfold shiftedPowerDiagonalAverage
  rw [hP, integral_div, integral_finsetSum _ (fun j _ => hI j)]
  simp_rw [hMean]
  have hnR : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem bulkDiagonalPowerMean_eq_avg {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (i : Fin n) (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) :
    bulkDiagonalPowerMean p law i E η r =
      ∫ x, shiftedPowerDiagonalAverage x E η r 0 ∂removedLaw p law n := by
  simpa only [bulkDiagonalPowerMean, removedLawAtCutoff_project] using
    integral_removedLawAtCutoff_shiftedPower_eq_avg p.toRemovalCutoff law i E η r hη hr

theorem norm_shiftedPowerDiagonalAverage_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E η r : ℝ) (hη : 0 < η) (hr : 0 ≤ r) :
    ‖shiftedPowerDiagonalAverage x E η r 0‖ ≤ η^(-r) := by
  have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold shiftedPowerDiagonalAverage
  rw [norm_div, hnC, Complex.norm_of_nonneg hnR.le]
  have hs := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
    norm_shiftedPower_diagonal_le x j E η r hη hr)
  apply (div_le_iff₀ hnR).mpr
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hs

/-- `rankperturbation`: removing one pivot moves the centered power average by
the averaged Hölder-rank error plus the omitted diagonal. -/
theorem norm_minorDiagonalPowerAverage_sub_full_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η r : ℝ) (hη : 0 < η) (hr : 0 < r) (hr₁ : r < 1) :
    ‖minorDiagonalPowerAverage x i E η r - shiftedPowerDiagonalAverage x E η r 0‖ ≤
      16/((n : ℝ)*η)^r + η^(-r)/(n : ℝ) := by
  let x₀ := zeroSites x {i}
  let f (j : Fin n) := shiftedPower r 0 (diagonalResolvent x j E η)
  let g (j : Fin n) := shiftedPower r 0 (diagonalResolvent x₀ j E η)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hA : ‖shiftedPowerDiagonalAverage x₀ E η r 0 - shiftedPowerDiagonalAverage x E η r 0‖ ≤
      16/((n : ℝ)*η)^r := by
    unfold shiftedPowerDiagonalAverage
    change ‖(∑ j, g j)/(n : ℂ) - (∑ j, f j)/(n : ℂ)‖ ≤ _
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, hnC, Complex.norm_of_nonneg hnR.le]
    have hTerm (j : Fin n) : ‖g j-f j‖ ≤
        4*‖diagonalResolvent x j E η - diagonalResolvent x₀ j E η‖^r := by
      have hi (y : UpperEntries n) : 0 ≤ (-Complex.I*diagonalResolvent y j E η).re := by
        rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
        exact (diagonalResolvent_im_pos y j E η hη).le
      have h := norm_cpow_real_sub_le_on_right hr hr₁ (hi x₀) (hi x)
      rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_sub_rev (diagonalResolvent x₀ j E η) (diagonalResolvent x j E η)] at h
      simpa only [f,g,shiftedPower,Complex.ofReal_zero,add_zero] using h
    calc
      _ ≤ (∑ j, 4*‖diagonalResolvent x j E η - diagonalResolvent x₀ j E η‖^r)/(n : ℝ) :=
        div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hTerm j)) hnR.le
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_div_assoc, show (16 : ℝ)=4*4 by norm_num, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (average_rpow_diagonal_zeroSite_sub_le x i E η r hη hr hr₁.le) (by norm_num)
  have hD : minorDiagonalPowerAverage x i E η r - shiftedPowerDiagonalAverage x₀ E η r 0 =
      -(g i)/(n : ℂ) := by
    unfold minorDiagonalPowerAverage shiftedPowerDiagonalAverage
    rw [← sub_div]
    congr 1
    have he : (Finset.univ : Finset (ActiveSites (insert i ∅))) =
        (Finset.univ : Finset (Fin n)).subtype (fun j : Fin n => j ∉ insert i (∅ : Finset (Fin n))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_subtype]
    change (∑ j : ActiveSites (insert i ∅), g j) - (∑ j, g j) = _
    rw [he, Finset.sum_subtype_eq_sum_filter]
    have hErase : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => j ∉ insert i (∅ : Finset (Fin n))) =
        Finset.univ.erase i := by ext j; simp [eq_comm]
    rw [hErase, ← Finset.sum_erase_add _ g (Finset.mem_univ i)]
    ring
  have hI : ‖minorDiagonalPowerAverage x i E η r - shiftedPowerDiagonalAverage x₀ E η r 0‖ ≤ η^(-r)/(n : ℝ) := by
    rw [hD,norm_div,norm_neg,hnC,Complex.norm_of_nonneg hnR.le]
    exact div_le_div_of_nonneg_right (norm_shiftedPower_diagonal_le x₀ i E η r hη hr.le) hnR.le
  calc
    _ ≤ ‖minorDiagonalPowerAverage x i E η r - shiftedPowerDiagonalAverage x₀ E η r 0‖ +
        ‖shiftedPowerDiagonalAverage x₀ E η r 0 - shiftedPowerDiagonalAverage x E η r 0‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (minorDiagonalPowerAverage x i E η r - shiftedPowerDiagonalAverage x₀ E η r 0)
        (shiftedPowerDiagonalAverage x₀ E η r 0 - shiftedPowerDiagonalAverage x E η r 0)
    _ ≤ _ := by linarith only [hI,hA]


/-- A logarithm-squared tail eventually dominates any fixed power of the size. -/
theorem eventually_exp_neg_logSq_div_le_nat_rpow {C : ℝ} (hC : 0 < C) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(Real.log n)^2/C) ≤ (n : ℝ)^(-q) := by
  let hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (q*C), eventually_ge_atTop (1 : ℕ)] with n hL hN
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hL₀ : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  change q*C ≤ Real.log n at hL
  have hL₂ := mul_le_mul_of_nonneg_right hL hL₀
  rw [Real.rpow_def_of_pos hnR]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hC).2
  nlinarith only [hL₂]

/-- `expectationfnear2`: the expected centered power fluctuation is controlled
at its natural height scale, uniformly over the entry product law. -/
theorem eventually_integral_norm_centered_shiftedPowerDiagonalAverage_le {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : UpperIndex n → Measure ℝ,
    ∀ [∀ a, IsProbabilityMeasure (μ a)], ∀ E η : ℝ, 0 < η →
      let P := Measure.pi μ
      let F := fun x : UpperEntries n => shiftedPowerDiagonalAverage x E η r 0
      (∫ x, ‖F x - ∫ y, F y ∂P‖ ∂P) ≤
        5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r) := by
  obtain ⟨C,hC,hTail⟩ := powerDiagonalAverage_concentration hr hr₁
  let hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exp_neg_logSq_div_le_nat_rpow hC (r/2),
    eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop (1 : ℝ)] with n hExp hN hL
  intro μ _ E η hη P F
  let L := Real.log n
  let d := (n : ℝ)^(-r/2)*η^(-r)
  let t := L^r*d
  let m := ∫ x, F x ∂P
  let B := {x | t ≤ ‖F x-m‖}
  have hn : 0 < n := Nat.succ_le_iff.mp hN
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos hnR _) (Real.rpow_pos_of_pos hη _)
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hLp _) hd
  have hηPow : 0 < η^r := Real.rpow_pos_of_pos hη _
  have hRate : (n : ℝ)*(η^r*t)^(2/r) = L^2 := by
    have hNorm : η^r*t = L^r*(n : ℝ)^(-r/2) := by
      dsimp only [t,d]
      rw [Real.rpow_neg hη.le]
      field_simp [hηPow.ne']
    rw [hNorm, Real.mul_rpow (Real.rpow_nonneg hLp.le _) (Real.rpow_nonneg hnR.le _),
      ← Real.rpow_mul hLp.le, ← Real.rpow_mul hnR.le,
      show r*(2/r)=2 by field_simp [hr.ne'], show -r/2*(2/r)=-1 by field_simp [hr.ne']]
    rw [Real.rpow_ofNat, Real.rpow_neg_one]
    field_simp [hnR.ne']
  have hT := hTail n hn μ E η t hη ht
  change P.real B ≤ 2*Real.exp (-(n : ℝ)*(η^r*t)^(2/r)/C) at hT
  rw [neg_mul, hRate] at hT
  have hB : P.real B ≤ 2*(n : ℝ)^(-r/2) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [L,neg_div] using hExp
  have hFI : Integrable F P := integrable_shiftedPowerDiagonalAverage P E η hη hr le_rfl
  have hOne : P.real (univ : Set (UpperEntries n)) = 1 := by simp [Measure.real]
  have hm : ‖m‖ ≤ η^(-r) := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun x =>
      norm_shiftedPowerDiagonalAverage_le hn x E η r hη hr.le)
    simpa only [hOne, mul_one] using h
  let b := B.indicator (fun _ : UpperEntries n => 2*η^(-r))
  have hBm : MeasurableSet B := measurableSet_le measurable_const
    ((measurable_shiftedPowerDiagonalAverage E η r 0 hη le_rfl).sub_const m).norm
  have hb : Integrable b P := (integrable_const _).indicator hBm
  have hPt (x : UpperEntries n) : ‖F x-m‖ ≤ t+b x := by
    by_cases hx : x ∈ B
    · rw [show b x = 2*η^(-r) from indicator_of_mem hx _]
      have h := (norm_sub_le (F x) m).trans
        (add_le_add (norm_shiftedPowerDiagonalAverage_le hn x E η r hη hr.le) hm)
      linarith only [h,ht]
    · rw [show b x = 0 from indicator_of_notMem hx _, add_zero]
      exact le_of_lt (lt_of_not_ge hx)
  change (∫ x, ‖F x-m‖ ∂P) ≤ _
  calc
    _ ≤ ∫ x, t+b x ∂P := integral_mono (hFI.sub (integrable_const m)).norm
      ((integrable_const t).add hb) hPt
    _ = t + P.real B * (2*η^(-r)) := by
      rw [integral_add (integrable_const t) hb]
      simp only [b,integral_indicator_const _ hBm,smul_eq_mul,integral_const,hOne,one_mul]
    _ ≤ t + 4*d := by
      have hScale := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2*η^(-r))
      dsimp only [d]
      linarith only [hScale]
    _ ≤ 5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r) := by
      have hPow : L^r ≤ L^2 := (Real.rpow_le_rpow_of_exponent_le hL
        (by linarith : r ≤ 2)).trans_eq (Real.rpow_ofNat L 2)
      have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
      change L^r*d+4*d ≤ _
      calc
        _ ≤ L^2*d+4*(L^2*d) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hPow hd.le)
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd.le hL₂) (by norm_num))
        _ = _ := by dsimp [d,L]; ring

end LevyProbe
