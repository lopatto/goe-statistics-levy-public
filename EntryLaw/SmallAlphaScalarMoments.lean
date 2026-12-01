module

public import EntryLaw.SmallAlphaExpectationBudget

/-! Exact scalar moment comparisons around the small-energy cavity equations. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace LevyProbe

private theorem norm_cpow_real_neg_eq_norm_inverse_rpow (z : ℂ) (q : ℝ) :
    ‖z^(-(q : ℝ) : ℂ)‖ = ‖z⁻¹‖^q := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real, norm_inv, ← Real.rpow_neg_eq_inv_rpow]

private theorem integral_abs_inverse_norm_rpow_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Ω → ℂ} (hA : Measurable A) (hB : Measurable B)
    {η q : ℝ} (hη : 0 < η) (hq : 0 ≤ q)
    (h : ∀ x, η ≤ (A x).re ∧ η ≤ (B x).re) :
    (∫ x, |‖(A x)⁻¹‖^q-‖(B x)⁻¹‖^q| ∂μ) ≤
      ∫ x, ‖(A x)^(-(q : ℝ) : ℂ)-(B x)^(-(q : ℝ) : ℂ)‖ ∂μ := by
  let f (x : Ω) := (A x)^(-(q : ℝ) : ℂ)
  let g (x : Ω) := (B x)^(-(q : ℝ) : ℂ)
  have hFI : Integrable f μ := integrable_cpow_neg_of_re_ge μ hA hq hη (fun x => (h x).1)
  have hGI : Integrable g μ := integrable_cpow_neg_of_re_ge μ hB hq hη (fun x => (h x).2)
  simp_rw [← norm_cpow_real_neg_eq_norm_inverse_rpow]
  exact integral_mono (hFI.norm.sub hGI.norm).abs (hFI.sub hGI).norm
    (fun x => abs_norm_sub_norm_le (f x) (g x))

private theorem negInvPowerMatches {A : ℂ} (hA : 0 < A.re) (k : ℝ) :
    A⁻¹^(k : ℂ) = A^(-(k : ℝ) : ℂ) := inv_cpow_of_re_pos hA k

/-- The paired expression preserves the actual two scalar moment errors in
`expectationsst`, and the corresponding errors after stable replacement.
The right hand sides use the original two powers. -/
theorem eventually_smallAlpha_scalar_cavity_moments {α s ε k : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1)
    (hk : 0 < k) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N) (E η : ℝ), 0 < η → η ≤ ε⁻¹ →
      (N : ℝ)^(ε-s/α) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂(removedLawAtCutoff p law N)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law N)) ≤ ε⁻¹ →
      let P := coupledUpperPairs law N
      let S (x : UpperIndex N → ℝ × ℝ) := diagonalCavitySum (removedFromPairs p x) i E η
      let Z (x : UpperIndex N → ℝ × ℝ) := stableDiagonalCavitySum p x i E η
      let D (x : UpperIndex N → ℝ × ℝ) := diagonalResolvent (removedFromPairs p x) i E η
      let A (x : UpperIndex N → ℝ × ℝ) := cavityDenominator E η (S x)
      let B (x : UpperIndex N → ℝ × ℝ) := cavityDenominator E η (Z x)
      let R₁ := K*(Real.log N)^K*((N : ℝ)*η^2)^(-α/8)
      let R₂ := K*(Real.log N)^K*(N : ℝ)^(-4*removalComparisonExponent p)
      ((∫ x, |‖D x‖^k-‖(A x)⁻¹‖^k| ∂P) ≤ R₁ ∧
        (∫ x, ‖(-Complex.I*D x)^(k : ℂ)-(A x)^(-(k : ℝ) : ℂ)‖ ∂P) ≤ R₁) ∧
      ((∫ x, |‖(A x)⁻¹‖^k-‖(B x)⁻¹‖^k| ∂P) ≤ R₂ ∧
        (∫ x, ‖(A x)^(-(k : ℝ) : ℂ)-(B x)^(-(k : ℝ) : ℂ)‖ ∂P) ≤ R₂) := by
  obtain ⟨K,hK,hBudget⟩ := eventually_smallAlpha_cavity_expectationBudget
    hα hs hε (k := k) (a := k) (b := 1) hk.le hk.le zero_le_one p law
  refine ⟨K,hK,?_⟩
  filter_upwards [hBudget] with N hBudget
  intro i j E η hη hHt hHeight hMean hSecond P S Z D A B R₁ R₂
  obtain ⟨ℓ,v₁,v₂,hℓ,hv₁,hv₂,hBudget₁,hBudget₂⟩ := hBudget i j E η hη hHt hHeight hMean hSecond
  let C := singleCavityDenominators p i E η
  let A' (x : UpperIndex N → ℝ × ℝ) := (C x).1
  let B' (x : UpperIndex N → ℝ × ℝ) := (C x).2.1
  let F (x : UpperIndex N → ℝ × ℝ) := (C x).2.2
  let G := cavityDenominatorsGood p ∅ i E η ℓ
  have hG := measurableSet_cavityDenominatorsGood p ∅ i E η ℓ hη.ne'
  have hCM := measurable_singleCavityDenominators p i E η hη.ne'
  have hAM : Measurable A' := hCM.fst
  have hBM : Measurable B' := hCM.snd.fst
  have hFM : Measurable F := hCM.snd.snd
  have hBase := singleCavityDenominators_re_ge p i E η hη
  have hLo₁ (x) : η ≤ (F x).re ∧ η ≤ (A' x).re := ⟨(hBase x).2.2,(hBase x).1⟩
  have hLo₂ (x) : η ≤ (A' x).re ∧ η ≤ (B' x).re := ⟨(hBase x).1,(hBase x).2.1⟩
  have hHi₁ (x) (hx : x ∈ G) : ℓ ≤ (F x).re ∧ ℓ ≤ (A' x).re := ⟨hx.2.2,hx.1⟩
  have hHi₂ (x) (hx : x ∈ G) : ℓ ≤ (A' x).re ∧ ℓ ≤ (B' x).re := ⟨hx.1,hx.2.1⟩
  have hI₁ : (∫ x, ‖(F x)^(-(k : ℝ) : ℂ)-(A' x)^(-(k : ℝ) : ℂ)‖ ∂P) ≤ R₁ := by
    have hI := integral_norm_cpow_neg_sub_le_good_bad P hFM hAM hk.le hη hℓ hv₁ hLo₁ hG hHi₁
    exact hI.trans (by simpa only [mul_one] using hBudget₁)
  have hI₂ : (∫ x, ‖(A' x)^(-(k : ℝ) : ℂ)-(B' x)^(-(k : ℝ) : ℂ)‖ ∂P) ≤ R₂ := by
    have hI := integral_norm_cpow_neg_sub_le_good_bad P hAM hBM hk.le hη hℓ hv₂ hLo₂ hG hHi₂
    exact hI.trans (by simpa only [mul_one] using hBudget₂)
  have hAbs₁ := (integral_abs_inverse_norm_rpow_sub_le P hFM hAM hη hk.le hLo₁).trans hI₁
  have hAbs₂ := (integral_abs_inverse_norm_rpow_sub_le P hAM hBM hη hk.le hLo₂).trans hI₂
  have hEqA (x : UpperIndex N → ℝ × ℝ) : A' x = A x := by
    simp only [A',A,C,S,singleCavityDenominators,activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne']
  have hEqB (x : UpperIndex N → ℝ × ℝ) : B' x = B x := by
    simp only [B',B,C,Z,singleCavityDenominators,activeStableCavitySum_empty_eq _ _ _ _ _ hη.ne']
  have hEqF (x : UpperIndex N → ℝ × ℝ) : (F x)⁻¹ = -Complex.I*D x := by
    simp only [F,D,C,singleCavityDenominators,activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne',
      activePivotError_empty_eq _ _ _ _ hη.ne',negI_mul_diagonalResolvent_eq_cavityDenominator_inv _ _ _ _ hη.ne']
  have hPowF (x : UpperIndex N → ℝ × ℝ) : (F x)^(-(k : ℝ) : ℂ) = (-Complex.I*D x)^(k : ℂ) := by
    rw [← negInvPowerMatches (hη.trans_le (hLo₁ x).1), hEqF]
  have hNormF (x : UpperIndex N → ℝ × ℝ) : ‖(F x)⁻¹‖ = ‖D x‖ := by
    rw [hEqF,norm_mul,norm_neg,Complex.norm_I,one_mul]
  simp_rw [hEqA,hPowF] at hI₁
  simp_rw [hEqA,hNormF] at hAbs₁
  simp_rw [hEqA,hEqB] at hI₂ hAbs₂
  exact ⟨⟨hAbs₁,hI₁⟩,⟨hAbs₂,hI₂⟩⟩

end LevyProbe
