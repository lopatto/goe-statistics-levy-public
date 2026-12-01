module

public import Local.BulkApproxFixedPoint
public import Local.BulkBootstrapPoint
public import Local.BulkScalarStability
public import Local.BulkTraceConcentration
public import Local.BulkTraceMean

/-! Initialize the actual bulk local-law bootstrap at the large starting height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- `largezc`: the pointwise bulk event at the deterministic starting height,
with the sharper trace-concentration failure probability. -/
theorem eventually_bulkHighPointGood {α ϖ κ H : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ₀ : 0 ≤ ϖ) (hκ : 0 < κ) (hH : 1 < H)
    (p : Cutoffs α) (law : EntryLaw α)
    (hκ₁ : κ < α*(1-2*ϖ)/8) (hκ₂ : κ < 2*removalComparisonExponent p.toRemovalCutoff)
    (hκ₃ : κ < 1/2-ϖ)
    (hHigh : ∀ z X Y : ℂ, H ≤ z.im → sector (α/2) Y →
      ‖Y-fixedPoint α z‖+‖Complex.I*X-stieltjes α z‖ ≤
        3*‖Y-phi α z Y‖+‖X-psi α z Y‖) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℝ,
      (removedLaw p law n).real (bulkPointGood p law E H κ)ᶜ ≤
        4*Real.exp (-(Real.log n)^2) := by
  have hϖ : ϖ < 1/2 := by linarith only [hκ,hκ₃]
  have hH₀ : 0 < H := zero_lt_one.trans hH
  have hApprox := eventually_bulkApproxFixedPoint_le_rpow hα hϖ hH₀
    (δ := 1) zero_lt_one p law (a := 1/8) (by norm_num) hκ₁ hκ₂
  filter_upwards [hApprox,eventually_bulk_traceDeviation_le hκ₃,eventually_gt_atTop (0 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with n hApprox hDev hn hLog
  intro E
  have hnR : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hFloor : (n : ℝ)^(-ϖ) ≤ H :=
    (Real.rpow_le_one_of_one_le_of_nonpos hnR (neg_nonpos.mpr hϖ₀)).trans hH.le
  let μ := removedLaw p law n
  let z := (E : ℂ)+Complex.I*(H : ℂ)
  let ℓ := (Real.log n)^(-30/(α-1))
  let t := 4*Real.log n/(Real.sqrt n*H)
  let m := ∫ x, traceResolvent x E H ∂μ
  let D := {x : UpperEntries n | t < ‖traceResolvent x E H-m‖}
  let A := (n : ℝ)^(-κ)
  have hz : z.im = H := by simp [z,Complex.mul_im]
  have hzMod : 1 ≤ ‖z‖ := hH.le.trans (hz ▸ Complex.im_le_norm z)
  have hℓ : ℓ ≤ H := by
    refine (Real.rpow_le_one_of_one_le_of_nonpos hLog ?_).trans hH.le
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hα.1.le)
  have hOK : (coupledUpperPairs law n).real
      (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E H ℓ)ᶜ ≤ (n : ℝ)^(-10 : ℝ) := by
    rw [cavityDenominatorLevelGood_eq_univ_of_height p.toRemovalCutoff 0 E H ℓ hH₀ hℓ,compl_univ,measureReal_empty]
    positivity
  have hA (j : Fin n) :
      ‖bulkDiagonalPowerMean p law j E H (α/2)-fixedPoint α z‖ +
        ‖Complex.I*bulkDiagonalPowerMean p law j E H 1-stieltjes α z‖ ≤ (1/2)*A := by
    let X := bulkDiagonalPowerMean p law j E H 1
    let Y := bulkDiagonalPowerMean p law j E H (α/2)
    have hY : sector (α/2) Y :=
      sector_bulkDiagonalPowerMean p law j E H (α/2) hH₀
        (half_pos (zero_lt_one.trans hα.1)) (by linarith [hα.2])
    have hBound := hHigh z X Y hz.ge hY
    have hMod : 1 ≤ ‖(E : ℂ)+(H : ℂ)*Complex.I‖ := by
      simpa only [z,mul_comm Complex.I] using hzMod
    have ht := hApprox j E H hH₀ hFloor le_rfl hOK hMod
    rw [← show z = (E : ℂ)+(H : ℂ)*Complex.I by unfold z; ring] at ht
    change ‖Y-phi α z Y‖ ≤ (1/8)*A ∧ ‖X-psi α z Y‖ ≤ (1/8)*A at ht
    change ‖Y-fixedPoint α z‖+‖Complex.I*X-stieltjes α z‖ ≤ (1/2)*A
    linarith only [hBound,ht.1,ht.2]
  have hTrace : ‖m-stieltjes α z‖ ≤ (1/2)*A := by
    let i : Fin n := ⟨0,hn⟩
    have h := hA i
    have hX := bulkDiagonalPowerMean_one_eq_rotatedTraceMean p law i E H hH₀
    change bulkDiagonalPowerMean p law i E H 1 = -Complex.I*m at hX
    rw [hX,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul] at h
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hFixed (j : Fin n) :
      ‖bulkDiagonalPowerMean p law j E H (α/2)-fixedPoint α z‖ ≤ A := by
    calc
      _ ≤ ‖bulkDiagonalPowerMean p law j E H (α/2)-fixedPoint α z‖ +
          ‖Complex.I*bulkDiagonalPowerMean p law j E H 1-stieltjes α z‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ (1/2)*A := hA j
      _ ≤ A := mul_le_of_le_one_left (by positivity : 0 ≤ A) (by norm_num)
  have hDiag (x : UpperEntries n) (j : Fin n) :
      ‖diagonalResolvent x j E H‖ ≤ (Real.log n)^(30/(α-1)) := by
    refine (norm_diagonalResolvent_le_inv x j E H hH₀).trans ?_
    refine (one_div_le_one_div_of_le zero_lt_one hH.le).trans ?_
    rw [one_div_one]
    exact Real.one_le_rpow hLog (div_nonneg (by norm_num) (sub_nonneg.mpr hα.1.le))
  have hSub : (bulkPointGood p law E H κ)ᶜ ⊆ D := by
    intro x hx
    by_contra hOut
    apply hx
    have hT : ‖traceResolvent x E H-m‖ ≤ t := not_lt.mp hOut
    have hT' := hT.trans (hDev H hH₀ hFloor)
    refine ⟨?_,hDiag x,hFixed⟩
    have hTriangle := norm_add_le (traceResolvent x E H-m) (m-stieltjes α z)
    rw [sub_add_sub_cancel] at hTriangle
    change ‖traceResolvent x E H-stieltjes α z‖ ≤ A
    linarith only [hTriangle,hT',hTrace]
  exact (measureReal_mono hSub).trans (measureReal_removedLaw_traceDeviation_le p law hn E H hH₀)


/-- `largezc`: one height can be chosen before the entry law and the lower scale. -/
theorem exists_bulkHighPointGood {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∃ H > (1 : ℝ), ∀ (p : Cutoffs α) (law : EntryLaw α) (ϖ κ : ℝ),
      0 ≤ ϖ → 0 < κ → κ < α*(1-2*ϖ)/8 → κ < 2*removalComparisonExponent p.toRemovalCutoff →
      κ < 1/2-ϖ →
      ∀ᶠ n : ℕ in atTop, ∀ E : ℝ,
        (removedLaw p law n).real (bulkPointGood p law E H κ)ᶜ ≤
          4*Real.exp (-(Real.log n)^2) := by
  obtain ⟨H,hH,h⟩ := exists_bulkHigh_residual_bound hα.1 hα.2
  exact ⟨H,hH,fun p law _ _ hϖ₀ hκ hκ₁ hκ₂ hκ₃ =>
    eventually_bulkHighPointGood hα hϖ₀ hκ hH p law hκ₁ hκ₂ hκ₃ h⟩

end LevyProbe
