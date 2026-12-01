module

public import EntryLaw.SmallAlphaGaussianAngularComparison

/-! Transfer an independent-product angular resolvent bound to the true
active removed minor at the manuscript's logarithmic scale. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- Once the weighted resolvent average is concentrated for upper product
laws, removing the deterministic pivot yields the `znearexpectation` bound on
the exact removed matrix. -/
theorem smallAlphaMinorAngularConcentration_of_diagonal {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (p : RemovalCutoff α) (law : EntryLaw α) {D : ℝ} (hD : 0 < D)
    (hDiagonal : ∀ (n : ℕ), 0 < n → ∀ (μ : UpperIndex n → Measure ℝ),
      ∀ [∀ j, IsProbabilityMeasure (μ j)], ∀ (E η : ℝ) (hη : 0 < η), ∀ v : ℝ, 0 < v →
      let Q := Measure.pi μ
      let A (x : UpperEntries n) := angularDiagonalEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x E η hη
      Q.real {x | v*η^(-α/2) ≤ ‖A x-(∫ y, A y ∂Q)‖} ≤
        D*v^(-1/s)*Real.exp (-(n : ℝ)*v^(2/s)/D)) :
    SmallAlphaMinorAngularConcentration α s hα hs p law := by
  let C := max 1 (2*D)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop D,hLog.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)]
    with n hLD hL₁ hN
  intro i E η hη Q U
  let L := Real.log n
  let v := (L/Real.sqrt n)^s
  let μ := (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν)))
  let μpad := paddedUpperMarginal {i} (fun _ : UpperIndex n => μ)
  let Qpad := Measure.pi μpad
  let A (x : UpperEntries n) := angularDiagonalEmpirical (half_pos hα.1) (by linarith [hα.2]) hs x E η hη
  have hn := Nat.succ_le_iff.mp hN
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS := Real.sqrt_pos.mpr hn'
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hv : 0 < v := Real.rpow_pos_of_pos (div_pos hL hS) _
  have hMeas : Measurable (middlePart ((n : ℝ)^(-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  have hQ : Q = Measure.pi (fun _ : UpperIndex n => μ) := removedLawAtCutoff_eq_pi_map p law n
  have hEq := measureReal_centered_angularMinor_eq_padded (half_pos hα.1) (by linarith [hα.2]) hs i
    (fun _ => μ) E η hη (v*η^(-α/2))
  have hBase : Q.real {x | v*η^(-α/2) < ‖U x-(∫ y, U y ∂Q)‖} ≤
      D*v^(-1/s)*Real.exp (-(n : ℝ)*v^(2/s)/D) := by
    rw [hQ]
    have hSub : {x | v*η^(-α/2) < ‖A x-(∫ y, A y ∂Qpad)‖} ⊆
        {x | v*η^(-α/2) ≤ ‖A x-(∫ y, A y ∂Qpad)‖} := by
      intro x hx
      exact (show v*η^(-α/2) < ‖A x-(∫ y, A y ∂Qpad)‖ from hx).le
    exact hEq.trans_le ((measureReal_mono hSub).trans (hDiagonal n hn μpad E η hη v hv))
  have hRecip : v^(-1/s) = Real.sqrt n/L := by
    dsimp only [v]
    rw [← Real.rpow_mul (div_nonneg hL.le hS.le),show s*(-1/s) = -1 by field_simp [hs.ne'],
      Real.rpow_neg_one,inv_div]
  have hPow : (n : ℝ)*v^(2/s) = L^2 := by
    dsimp only [v]
    rw [← Real.rpow_mul (div_nonneg hL.le hS.le),show s*(2/s) = 2 by field_simp [hs.ne'],
      Real.rpow_two,div_pow,Real.sq_sqrt hn'.le]
    field_simp [hn'.ne']
  rw [hRecip,show -(n : ℝ)*v^(2/s) = -L^2 by rw [neg_mul,hPow]] at hBase
  have hThresh : v*η^(-α/2) ≤ C*(Real.log n/Real.sqrt n)^s*η^(-α/2) := by
    have hc : 1 ≤ C := le_max_left _ _
    dsimp only [v,L]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) hc)
      (Real.rpow_nonneg hη.le _)
  exact (measureReal_mono (fun _ hx => hThresh.trans_lt hx)).trans
    (hBase.trans (gaussianAngularPrefactor_le hD (le_max_right _ _) hn hLD hL₁))

end LevyProbe
