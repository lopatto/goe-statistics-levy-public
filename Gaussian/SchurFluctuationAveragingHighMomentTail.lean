module

public import Gaussian.SchurFluctuationAveragingHighMomentReduction
public import Gaussian.SchurFluctuationAveragingDiagonalTail
public import Gaussian.SchurFluctuationAveragingGood
import Gaussian.SchurFluctuationAveragingError
import Gaussian.GOEConditioning
import Gaussian.GOEStart

/-! Weak to sharp trace probability using a higher moment of the Schur average. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Markov's inequality at a positive integer moment, with the threshold
expressed in the original norm. -/
theorem measureReal_norm_gt_le_powMoment_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℂ} {k : ℕ}
    (hf : Integrable (fun y => ‖f y‖^k) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {y | t < ‖f y‖} ≤ (∫ y, ‖f y‖^k ∂μ)/t^k := by
  have hSub : {y | t < ‖f y‖} ⊆ {y | t^k ≤ ‖f y‖^k} :=
    fun _ hy => pow_le_pow_left₀ ht.le (le_of_lt hy) _
  apply (le_div_iff₀ (pow_pos ht k)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (pow_nonneg ht.le _)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _) hf _)

/-- For `universalityperturbation2`, a higher moment for the weighted Gaussian
Schur fluctuation gives a trace tail at the same scale, with separate weak
event and Gaussian diagonal failure probabilities. -/
theorem measureReal_gaussianFrom_traceResponse_gt_le_of_schurMoment {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 < s) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    {A c b R D L t P K : ℝ} (hc : 0 < c) (hb : 0 < b) (hD : 0 ≤ D)
    (hL : 1 ≤ L) (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    let μ := gaussianFrom u s
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let d := fun i => symmetricFill u i i
    let C := 4*(1+1/c)+200000*Real.sqrt (A+R+2)/c+2/c
    let ξ := C*L^2/Real.sqrt ((n : ℝ)*η)
    let q (i : Fin n) := (inversePole d w i)^2/(n : ℂ)
    let Z (y : UpperEntries n) := ∑ i, q i * gaussianSchurFluctuation y s i ∅ E η
    c ≤ m₀.im → m₀.im ≤ A →
    b ≤ (characteristicSlope d s w).re →
    D*ξ ≤ R → (D/c+1)*ξ ≤ 1/2 →
    μ.real {y | D*ξ < ‖traceResolvent y E η-m₀‖} ≤ P →
    (∫ y, ‖Z y‖^k ∂μ) ≤ K^k →
    μ.real {y | (t+(4*L*Real.sqrt (2*A/c)+2*A/c)*((n : ℝ)*η)⁻¹+
      2*A*((D/c+1)*ξ)^2)/b < ‖traceResolvent y E η-m₀‖} ≤
      P + ((n : ℝ)+1)*4*Real.exp (-L^2) + (K/t)^k := by
  intro μ w m₀ d C ξ q Z hLow hUp hSlope hNearR hSmall hWeak hMoment
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let N := (n : ℝ)
  let ρ := (N*η)⁻¹
  let f (y : UpperEntries n) := traceResolvent y E η-m₀
  let dNoise (y : UpperEntries n) := ∑ i, q i*(gaussianDiagonalIncrement u y i : ℂ)
  let rk (y : UpperEntries n) := ∑ i, q i*gaussianSchurRankCorrection y s i E η
  let avg (y : UpperEntries n) := ∑ i, q i*deformedDiagonalSchurError u y s i E η
  let τ := 4*L*Real.sqrt (2*A/c)*ρ
  let γ := (2*A/c)*ρ
  let r₂ := 2*A*((D/c+1)*ξ)^2
  let U := {y | D*ξ < ‖f y‖}
  let V := {y | ∃ i, deformedDiagonalSchurThreshold y s i E η L <
    ‖deformedDiagonalSchurError u y s i E η‖}
  let W := {y | τ < ‖dNoise y‖}
  let T := {y | t < ‖Z y‖}
  have hA : 0 ≤ A := hc.le.trans (hLow.trans hUp)
  have hξ : 0 ≤ ξ := by unfold ξ C; positivity
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hηw : η ≤ w.im := by
    change η ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (hc.le.trans hLow))
  have hcw : c*s ≤ w.im := by
    change c*s ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    linarith only [hη,mul_le_mul_of_nonneg_right hLow hs.le]
  obtain ⟨_,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs.le hη
  have hWT : (stieltjesVector d w).im ≤ A := by
    rw [hFix]
    exact hUp
  have hV : μ.real V ≤ N*4*Real.exp (-L^2) := by
    have h := measureReal_deformedDiagonal_grid_schurFailure_le u hDiag hs hL
      (fun _ : Unit => E) (fun _ => η) (fun _ => hη)
    simpa only [Fintype.card_unit,Nat.cast_one,one_mul,exists_const] using h
  have hW : μ.real W ≤ 4*Real.exp (-L^2) :=
    measureReal_gaussianDiagonalPoleAverage_gt_le hn u hs.le hη hηw hc hcw hA hWT hL₀
  have hInt : Integrable (fun y => ‖Z y‖^k) μ := by
    have hf : MemLp Z (k : ℝ≥0∞) μ := memLp_finsetSum _ fun i _ =>
      (memLp_gaussianSchurFluctuation_of_ne_top u s i ∅ E η hη (ENNReal.natCast_ne_top k)).const_mul (q i)
    exact hf.integrable_norm_pow hk.ne'
  have hT : μ.real T ≤ (K/t)^k :=
    (measureReal_norm_gt_le_powMoment_div hInt ht).trans (by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hMoment (pow_nonneg ht.le _))
  have hRank (y : UpperEntries n) : ‖rk y‖ ≤ γ :=
    norm_gaussianSchurRankPoleAverage_le hn u y hs.le E η hη (hη.trans_le hηw) hc hcw hA hWT
  have hEq (y : UpperEntries n) : avg y = dNoise y-Z y+rk y := by
    simp only [avg,dNoise,Z,rk,deformedDiagonalSchurError_eq_fluctuation u y s _ E η hη.ne',
      gaussianDiagonalIncrement,gaussianSchurRankCorrection,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hDom : {y | (t+τ+γ+r₂)/b < ‖f y‖} ⊆ ((U ∪ V) ∪ W) ∪ T := by
    intro y hy
    by_contra hy'
    have hNear : ‖f y‖ ≤ D*ξ := le_of_not_gt (fun h => hy' (Or.inl (Or.inl (Or.inl h))))
    have hErr (i : Fin n) : ‖deformedDiagonalSchurError u y s i E η‖ ≤ w.im*ξ :=
      deformedDiagonalSchurError_le_of_traceNear_and_good u y i hs.le hη hc hL hNη
        hLow hUp (hNear.trans hNearR) (le_of_not_gt fun h => hy' (Or.inl (Or.inl (Or.inr ⟨i,h⟩))))
    have hDn : ‖dNoise y‖ ≤ τ := le_of_not_gt (fun h => hy' (Or.inl (Or.inr h)))
    have hZn : ‖Z y‖ ≤ t := le_of_not_gt (fun h => hy' (Or.inr h))
    have hAvg : ‖avg y‖ ≤ t+τ+γ := by
      rw [hEq]
      have h := (norm_add_le (dNoise y-Z y) (rk y)).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add hDn hZn)) (hRank y))
      exact h.trans_eq (by ring)
    have hTrace : ‖f y‖ ≤ (‖avg y‖+r₂)/b :=
      norm_deformedTrace_sub_freeStieltjes_le_signedSchurAverage hn u y hDiag hs.le hη
        hc hb hD hξ hLow hUp hSlope hNear hErr hSmall
    exact (not_lt_of_ge (hTrace.trans (div_le_div_of_nonneg_right (add_le_add hAvg le_rfl) hb.le))) hy
  have hSum : μ.real (((U ∪ V) ∪ W) ∪ T) ≤ (P+N*4*Real.exp (-L^2)+4*Real.exp (-L^2))+(K/t)^k :=
    (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hWeak hV)) hW)) hT)
  change μ.real {y | (t+(4*L*Real.sqrt (2*A/c)+2*A/c)*ρ+r₂)/b < ‖f y‖} ≤ _
  rw [add_mul, ← add_assoc]
  exact ((measureReal_mono hDom).trans hSum).trans_eq (by unfold N; ring)

end LevyProbe
