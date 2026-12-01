module

public import Gaussian.MatrixBrownianLaw
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Exponential maximal control of a scalar Brownian increment over a deterministic interval. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace LevyProbe

theorem exists_measurable_continuous_brownian_version {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ W : Ω → C(ℝ≥0,ℝ), Measurable W ∧ ∀ᵐ ω ∂P, ∀ t, W ω t = B t ω := by
  classical
  let X (ω : Ω) : C(ℝ≥0,ℝ) := if h : Continuous (fun t => B t ω) then ⟨_,h⟩ else 0
  have hX : ∀ᵐ ω ∂P, ∀ t, X ω t = B t ω := by
    filter_upwards [hB.cont] with ω hω t
    simp only [X,dite_eq_left hω,ContinuousMap.coe_mk]
  have hEval (t : ℝ≥0) : AEMeasurable (fun ω => X ω t) P :=
    (hB.aemeasurable t).congr (hX.mono fun _ h => (h t).symm)
  have hM : AEMeasurable X P := ContinuousMap.aemeasurable_iff_eval.2 hEval
  refine ⟨hM.mk X,hM.measurable_mk,?_⟩
  filter_upwards [hM.ae_eq_mk,hX] with ω hEq h
  rw [← hEq]
  exact h

private theorem measureReal_brownian_signed_crossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hCont : ∀ ω, Continuous (fun t => W t ω))
    {T : ℝ≥0} (hT : 0 < T) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2 = 1) :
    P.real {ω | ∃ t ≤ T, r < σ*W t ω} ≤ Real.exp (-(r^2/(2*(T : ℝ)))) := by
  letI : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let V := (T : ℝ)
  have hV : 0 < V := hT
  let θ := σ*(r/V)
  let c := r^2/(2*V)
  let ε : ℝ≥0 := ⟨Real.exp c,(Real.exp_pos c).le⟩
  let Z := exponentialMartingale θ W
  have hZCont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u => Z u ω) (Ioi t) t := by
    filter_upwards with ω t _
    simp only [Z,exponentialMartingale_def]
    exact (((hCont ω).const_mul θ).sub (((NNReal.continuous_coe.const_mul (θ^2)).div_const 2))).rexp
      |>.continuousWithinAt
  have hMa := (hW.martingale_exponentialMartingale θ).submartingale.mul_measure_exists_le_lt_le
    (fun t ω => (exponentialMartingale_pos θ W t ω).le) hZCont ε
  rw [hW.toIsPreBrownianReal.integral_exponentialMartingale,ENNReal.ofReal_one] at hMa
  have hExp : P.real {ω | ∃ t ≤ T, (ε : ℝ) < Z t ω} ≤ Real.exp (-c) := by
    have h := ENNReal.toReal_mono (show (1 : ℝ≥0∞) ≠ ∞ by simp) hMa
    simp only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_one] at h
    have h' : Real.exp c*P.real {ω | ∃ t ≤ T, (ε : ℝ) < Z t ω} ≤ 1 := h
    rw [Real.exp_neg,← one_div]
    apply (le_div_iff₀ (Real.exp_pos c)).2
    rwa [mul_comm]
  have hIncl : {ω | ∃ t ≤ T, r < σ*W t ω} ⊆ {ω | ∃ t ≤ T, (ε : ℝ) < Z t ω} := by
    rintro ω ⟨t,ht,hw⟩
    refine ⟨t,ht,?_⟩
    change Real.exp c < exponentialMartingale θ W t ω
    rw [exponentialMartingale_def,Real.exp_lt_exp]
    have hRV : 0 < r/V := div_pos hr hV
    have hFirst := mul_lt_mul_of_pos_left hw hRV
    have hθ : θ*W t ω = (r/V)*(σ*W t ω) := by unfold θ; ring
    have hTterm : θ^2*V/2 = c := by
      unfold θ c
      rw [mul_pow,hσ,one_mul]
      field_simp [hV.ne']
      <;> ring
    have hCut : θ^2*(t : ℝ)/2 ≤ c := by
      rw [← hTterm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (t : ℝ) ≤ (T : ℝ) from ht) (sq_nonneg θ)) (by norm_num)
    have hStart : r/V*r = 2*c := by unfold c; ring
    change c < θ*W t ω-θ^2*(t : ℝ)/2
    rw [hθ]
    linarith only [hFirst,hCut,hStart]
  exact (measureReal_mono hIncl).trans hExp

/-- A scalar Brownian path stays within its origin over an entire shifted
cell with the two-sided Gaussian maximal tail. -/
theorem measureReal_brownian_cell_abs_increment_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (a : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ∃ t ≤ T, r < |B (a+t) ω-B a ω|} ≤
      2*Real.exp (-(r^2/(2*(T : ℝ)))) := by
  letI : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W,hW,hEq⟩ := exists_measurable_continuous_brownian_version hB
  let X := fun t : ℝ≥0 => fun ω => W ω t
  have hP : IsPreBrownianReal X P := hB.toIsPreBrownianReal.congr fun t =>
    hEq.mono fun ω h => (h t).symm
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) :=
    ((ContinuousMap.measurable_eval (Y := ℝ) t).comp hW).stronglyMeasurable
  let Y := fun t : ℝ≥0 => fun ω => X (a+t) ω-X a ω
  have hShift := (hP.isFilteredPreBrownianReal_natural hXm).shift a
  have hY (ω : Ω) : Continuous (fun t => Y t ω) :=
    ((W ω).continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hPlus := measureReal_brownian_signed_crossing_le hShift hY hT hr
    (show (1 : ℝ)^2=1 by norm_num)
  have hMinus := measureReal_brownian_signed_crossing_le hShift hY hT hr
    (show (-1 : ℝ)^2=1 by norm_num)
  have hOrig : {ω | ∃ t ≤ T, r < |B (a+t) ω-B a ω|} =ᵐ[P]
      {ω | ∃ t ≤ T, r < |Y t ω|} := by
    filter_upwards [hEq] with ω h
    exact exists_congr fun t => and_congr_right fun _ => by simp only [Y,X,h]
  rw [measureReal_congr hOrig]
  have hAbs : {ω | ∃ t ≤ T, r < |Y t ω|} ⊆
      {ω | ∃ t ≤ T, r < (1 : ℝ)*Y t ω} ∪ {ω | ∃ t ≤ T, r < (-1 : ℝ)*Y t ω} := by
    rintro ω ⟨t,ht,h⟩
    rw [lt_abs] at h
    rcases h with h|h
    · exact Or.inl ⟨t,ht,by simpa only [one_mul] using h⟩
    · exact Or.inr ⟨t,ht,by simpa only [neg_one_mul] using h⟩
  exact ((measureReal_mono hAbs).trans (measureReal_union_le _ _)).trans
    ((add_le_add hPlus hMinus).trans_eq (by ring))

end LevyProbe
