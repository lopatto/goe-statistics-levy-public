module

public import Local.BulkScalarInput

/-! The actual stable-row coefficient is close to the full mean at the manuscript rate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real Topology

namespace LevyProbe

private theorem integral_norm_minorDiagonalPowerAverage_sub_mean_le {α r : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η : ℝ)
    (hη : 0 < η) (hr : 0 < r) (hr₁ : r < 1) :
    let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
    let P := removedLaw p law n
    let Y := bulkDiagonalPowerMean p law i E η r
    (∫ m, ‖bulkMinorPowerAverage p i E η r m-Y‖ ∂Q) ≤
      16/((n : ℝ)*η)^r + η^(-r)/(n : ℝ) +
        ∫ x, ‖shiftedPowerDiagonalAverage x E η r 0 - ∫ y, shiftedPowerDiagonalAverage y E η r 0 ∂P‖ ∂P := by
  intro Q P Y
  let C := coupledUpperPairs law n
  let F := bulkMinorPowerAverage p i E η r
  let G := fun x : UpperEntries n => minorDiagonalPowerAverage x i E η r
  let A := fun x : UpperEntries n => shiftedPowerDiagonalAverage x E η r 0
  let minor (x : UpperIndex n → ℝ × ℝ) := (activeRowSplit ∅ i x).2
  let _ : IsProbabilityMeasure law.joint := law.probability
  have hMinor : MeasurePreserving minor C Q :=
    measurePreserving_snd.comp (measurePreserving_activeRowSplit law.joint ∅ i)
  have hRemoved : MeasurePreserving (removedFromPairs p.toRemovalCutoff (n := n)) C P :=
    ⟨measurable_removedFromPairs p.toRemovalCutoff n, map_coupledUpperPairs_removed p.toRemovalCutoff law n⟩
  have hF : Measurable (fun m => ‖F m-Y‖) :=
    ((measurable_bulkMinorPowerAverage p i E η r hη).sub_const Y).norm
  have hG : Measurable G := by
    unfold G minorDiagonalPowerAverage
    refine (Finset.measurable_fun_sum _ fun j _ => ?_).div_const _
    exact (continuous_shiftedPower_diagonal j.val E η r 0 hη le_rfl).measurable.comp (measurable_zeroSites {i})
  have hEq : (∫ m, ‖F m-Y‖ ∂Q) = ∫ x, ‖G x-Y‖ ∂P := by
    have h₁ : (∫ x, ‖F (minor x)-Y‖ ∂C) = ∫ m, ‖F m-Y‖ ∂Q := by
      rw [← integral_map hMinor.measurable.aemeasurable hF.aestronglyMeasurable, hMinor.map_eq]
    have h₂ : (∫ x, ‖G (removedFromPairs p.toRemovalCutoff x)-Y‖ ∂C) = ∫ x, ‖G x-Y‖ ∂P := by
      rw [← integral_map hRemoved.measurable.aemeasurable ((hG.sub_const Y).norm.aestronglyMeasurable),
        hRemoved.map_eq]
    rw [← h₁, ← h₂]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [show F (minor x) = G (removedFromPairs p.toRemovalCutoff x) from bulkMinorPowerAverage_activeRowSplit p x i E η r]
  let b := 16/((n : ℝ)*η)^r + η^(-r)/(n : ℝ)
  have hGInt : Integrable G P := by
    refine (integrable_const (b+η^(-r))).mono' hG.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    calc
      ‖G x‖ ≤ ‖G x - A x‖ + ‖A x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (G x-A x) (A x)
      _ ≤ _ := add_le_add (norm_minorDiagonalPowerAverage_sub_full_le x i E η r hη hr hr₁)
        (norm_shiftedPowerDiagonalAverage_le (Nat.zero_lt_of_lt i.isLt) x E η r hη hr.le)
  have hA : Integrable A P := integrable_shiftedPowerDiagonalAverage P E η hη hr le_rfl
  have hGdiff : Integrable (fun x => ‖G x-Y‖) P := (hGInt.sub (integrable_const Y)).norm
  have hAdiff : Integrable (fun x => ‖A x-Y‖) P := (hA.sub (integrable_const Y)).norm
  have hAY : Y = ∫ x, A x ∂P := bulkDiagonalPowerMean_eq_avg p law i E η r hη hr.le
  change ∫ m, ‖F m-Y‖ ∂Q ≤ b + ∫ x, ‖A x-∫ y, A y ∂P‖ ∂P
  rw [hEq, ← hAY]
  calc
    _ ≤ ∫ x, b+‖A x-Y‖ ∂P := integral_mono hGdiff ((integrable_const b).add hAdiff) fun x => by
      calc
        _ ≤ ‖G x-A x‖ + ‖A x-Y‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (G x-A x) (A x-Y)
        _ ≤ _ := add_le_add (norm_minorDiagonalPowerAverage_sub_full_le x i E η r hη hr hr₁) le_rfl
    _ = _ := by rw [integral_add (integrable_const b) hAdiff]; simp

/-- `xigamma`: finite-size stability input has expected absolute error at
most the manuscript's logarithmic rate, uniformly in spectral parameters at positive height. -/
theorem eventually_integral_norm_bulkScalarInput_sub_mean_le {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (p : Cutoffs α) (law : EntryLaw α) (i : Fin n)
      (E η : ℝ), 0 < η →
    let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
    let G := Measure.pi fun _ : ActiveSites (insert i ∅) => gaussianReal 0 1
    let Y := bulkDiagonalPowerMean p law i E η (α/2)
    (∫ m, ∫ g, ‖bulkScalarInput p i E η m g-Y‖ ∂G ∂Q) ≤
      C*(Real.log n)^2*(n : ℝ)^(-α/4)*η^(-α/2) := by
  let r := α/2
  have hr : 0 < r := half_pos hα.1
  have hr₁ : r < 1 := by dsimp [r]; linarith [hα.2]
  obtain ⟨C,hC,hRow⟩ := integral_norm_stableRowLaplaceInput_sub_average_le hα
  refine ⟨C+22, by positivity,?_⟩
  filter_upwards [eventually_integral_norm_centered_shiftedPowerDiagonalAverage_le hr hr₁,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)] with n hConc hLog
  intro p law i E η hη Q G Y
  let J := ActiveSites (insert i ∅)
  let M := PairedMinorEntries i
  let P := removedLaw p law n
  let W (v : M × (J → ℝ)) := bulkScalarInput p i E η v.1 v.2
  let U (m : M) := bulkMinorPowerAverage p i E η r m
  let F (x : UpperEntries n) := shiftedPowerDiagonalAverage x E η r 0
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure G := by dsimp only [G]; infer_instance
  let μ := law.joint.map (removalEntryValue p.toRemovalCutoff n)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_removalEntryValue p.toRemovalCutoff n).aemeasurable).2 inferInstance
  have hP : P = Measure.pi (fun _ : UpperIndex n => μ) := by
    unfold P
    rw [removedLaw_eq_pi_map]
    simp only [μ,map_removalEntryValue p.toRemovalCutoff law n, Cutoffs.toRemovalCutoff]
  have hWInt : Integrable W (Q.prod G) := integrable_bulkScalarInput hα p i Q E η hη
  have hUInt : Integrable U Q := integrable_bulkMinorPowerAverage p i Q E η r hη hr.le
  have hWMean : Integrable (fun v : M × (J → ℝ) => ‖W v-Y‖) (Q.prod G) :=
    (hWInt.sub (integrable_const Y)).norm
  have hWErr : Integrable (fun v : M × (J → ℝ) => ‖W v-U v.1‖) (Q.prod G) :=
    (hWInt.sub (hUInt.comp_fst G)).norm
  have hUerr : Integrable (fun v : M × (J → ℝ) => ‖U v.1-Y‖) (Q.prod G) :=
    ((hUInt.sub (integrable_const Y)).norm.comp_fst G)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hCard : Fintype.card J ≤ n := by rw [card_activeSites]; exact Nat.sub_le ..
  have hGaus (m : M) : (∫ g, ‖W (m,g)-U m‖ ∂G) ≤ C*η^(-r)/Real.sqrt n :=
    hRow hn hCard (conditionalMinorRotatedDiagonal p ∅ i E η m)
      (Real.rpow_nonneg hη.le _) (fun j => norm_bulkMinor_diagonalPower_le p i E η r hη hr.le m j)
  have hPConc : (∫ x, ‖F x - ∫ y, F y ∂P‖ ∂P) ≤ 5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r) := by
    rw [hP]
    exact hConc (fun _ => μ) E η hη
  have hUMean := integral_norm_minorDiagonalPowerAverage_sub_mean_le p law i E η hη hr hr₁
  have hTerm : (∫ m, ‖U m-Y‖ ∂Q) ≤ 16/((n : ℝ)*η)^r + η^(-r)/(n : ℝ) +
      5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r) :=
    hUMean.trans (add_le_add le_rfl hPConc)
  have hWBound : (∫ m, ∫ g, ‖W (m,g)-Y‖ ∂G ∂Q) ≤
      (C*η^(-r)/Real.sqrt n)+(∫ m, ‖U m-Y‖ ∂Q) := by
    rw [← integral_prod _ hWMean]
    calc
      _ ≤ ∫ v, ‖W v-U v.1‖ + ‖U v.1-Y‖ ∂(Q.prod G) :=
        integral_mono hWMean (hWErr.add hUerr) fun v => by
          simpa only [sub_add_sub_cancel] using norm_add_le (W v-U v.1) (U v.1-Y)
      _ = (∫ m, ∫ g, ‖W (m,g)-U m‖ ∂G ∂Q) + ∫ m, ‖U m-Y‖ ∂Q := by
        rw [integral_add hWErr hUerr, integral_prod _ hWErr, integral_prod _ hUerr]
        have hOne : G.real (univ : Set (J → ℝ)) = 1 := by
          rw [Measure.real, measure_univ]
          exact ENNReal.toReal_one
        simp only [integral_const,hOne,one_smul]
        rfl
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        exact (integral_mono hWErr.integral_prod_left (integrable_const _) hGaus).trans_eq (by simp)
  have hLogSq : 1 ≤ (Real.log n)^2 := one_le_pow₀ hLog
  let d := (n : ℝ)^(-r/2)*η^(-r)
  have hd : 0 ≤ d := by positivity
  have hPow (s : ℝ) (hs : r/2 ≤ s) : (n : ℝ)^(-s)*η^(-r) ≤ d :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn₁ (by simpa only [neg_div] using neg_le_neg hs))
      (Real.rpow_nonneg hη.le _)
  have h1 : C*η^(-r)/Real.sqrt n ≤ C*d := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hnR.le]
    calc
      _ = C*((n : ℝ)^(-(1/2 : ℝ))*η^(-r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow _ (by linarith)) hC.le
  have h2 : 16/((n : ℝ)*η)^r ≤ 16*d := by
    rw [div_eq_mul_inv, Real.mul_rpow hnR.le hη.le, mul_inv_rev, ← Real.rpow_neg hnR.le, ← Real.rpow_neg hη.le]
    calc
      _ = 16*((n : ℝ)^(-r)*η^(-r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow _ (by linarith)) (by norm_num)
  have h3 : η^(-r)/(n : ℝ) ≤ d := by
    rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg_one]
    exact hPow _ (by linarith)
  calc
    _ ≤ C*η^(-r)/Real.sqrt n + (16/((n : ℝ)*η)^r + η^(-r)/(n : ℝ) +
        5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r)) := hWBound.trans (add_le_add le_rfl hTerm)
    _ ≤ (C+22)*(Real.log n)^2*d := by
      have h := le_mul_of_one_le_left hd hLogSq
      rw [show 5*(Real.log n)^2*(n : ℝ)^(-r/2)*η^(-r) = 5*(Real.log n)^2*d by dsimp [d]; ring]
      nlinarith only [h1,h2,h3,h,mul_le_mul_of_nonneg_left h hC.le]
    _ = _ := by
      have hr₂ : -r/2 = -α/4 := by dsimp [r]; ring
      have hr₃ : -r = -α/2 := by dsimp [r]; ring
      rw [show d = (n : ℝ)^(-α/4)*η^(-α/2) from by dsimp only [d]; rw [hr₂,hr₃]]
      ring

end LevyProbe
