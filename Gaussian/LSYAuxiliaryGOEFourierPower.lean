module

public import Gaussian.LSYAuxiliaryGOEFourierComparison
public import Gaussian.GOEFourierBandAmplitude

/-! The exact central factorial cardinality is the only loss in (7.31).
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- The Lipschitz comparison for (7.31) loses one factor of the central
tuple count. Its probability error obeys the same power bound. -/
theorem exists_norm_lsy_auxiliaryGOEFourierComparison_power
    {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {Q : (Fin (k+1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQcompact : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ {n : ℕ}, 0 < n →
      let N := (n:ℝ)
      let J := goeCentralLabelTuples n k ⌊N^δ⌋₊
      let γ := (k+1:ℕ)*δ
      ∀ {r : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z Y : Ω → Fin n → ℝ} {t : ℝ}, 0 ≤ t →
      HasLaw Z (((goe n).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t • d)) P →
      AEMeasurable Y P → ∀ {shift : Ω → ℝ}, AEMeasurable shift P →
      ∀ {good : Set Ω}, MeasurableSet good → P.real goodᶜ ≤ N^(-r) →
      (∀ᵐ w ∂P.restrict good, ∀ j ∈ J, ∀ i,
        |N*semicircleDensity 0*(Z w (j i)/dysonOUScale t)-
          (Y w (j i)+shift w)| ≤ A*N^(-r)) →
      ∀ s, ‖(∫ w, ∑ j ∈ J, goeFourierBandTupleTest Q χ (fun i => Y w (j i)+shift w+s) ∂P)-
        goeUnfoldedFactorialExpectation J (goeFourierBandTupleTest Q χ) s‖ ≤ B*N^(γ-r) := by
  obtain ⟨L,B,hL,hB,hBand⟩ := norm_goeFourierBandExpectation_sub_coupled_le hQ hQcompact hχ hχcompact
  refine ⟨3^(k+1)*(L*A+2*B),by positivity,?_⟩
  intro n hn N J γ r Ω _ P _ Z Y t ht hZ hY shift hShift good hGood hBad hRow s
  have hC : 0 ≤ A*N^(-r) := by dsimp only [N]; positivity
  have h := hBand ht hZ hY hShift J hC hGood hRow s
  rw [norm_sub_rev] at h
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hCard : (J.card:ℝ) ≤ 3^(k+1)*N^γ := cast_card_goeCentralLabelTuples_le hn hδ
  have hTerm : L*(A*N^(-r))+2*B*P.real goodᶜ ≤ (L*A+2*B)*N^(-r) := by
    calc
      _ ≤ L*(A*N^(-r))+2*B*N^(-r) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hBad (show 0 ≤ 2*B by positivity))
      _ = _ := by ring
  refine h.trans ((mul_le_mul hCard hTerm (by positivity) (by positivity)).trans_eq ?_)
  calc
    _ = (3^(k+1)*(L*A+2*B))*(N^γ*N^(-r)) := by ring
    _ = _ := by rw [← Real.rpow_add hN,← sub_eq_add_neg]

end LevyProbe
