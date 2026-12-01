module

public import Gaussian.GOEFourierBandCoupledExpectation
public import Gaussian.DysonOUForward
import Mathlib.Probability.HasLaw

/-! The auxiliary endpoint in (7.31) uses the genuine stationary GOE law.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- Undo the deterministic additive-flow dilation before unfolding at zero. -/
theorem hasLaw_stationaryUnfolding_of_additiveGOE
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hZ : HasLaw Z (((goe n).map ascendingGOEEigenvalue).map
      (fun d => dysonOUScale t • d)) P) :
    HasLaw (fun w i => ((n:ℝ)*semicircleDensity 0)*(Z w i/dysonOUScale t))
      ((goe n).map goeAscendingUnfoldedTuple) P := by
  let a := dysonOUScale t
  let b := (n:ℝ)*semicircleDensity 0
  let f (v : Fin n → ℝ) : Fin n → ℝ := fun i => b*(v i/a)
  have hf : Measurable f := Measurable.of_eval fun i => ((measurable_pi_apply i).div_const _).const_mul _
  have hScale : Measurable (fun d : Fin n → ℝ => a • d) := by fun_prop
  have hAsc : Measurable (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) :=
    (continuous_ascendingGOEEigenvalues n).measurable
  have h := (hasLaw_map hf.aemeasurable).comp hZ
  change HasLaw (f ∘ Z) ((((goe n).map ascendingGOEEigenvalue).map
    (fun d : Fin n → ℝ => a • d)).map f) P at h
  rw [Measure.map_map hf hScale,Measure.map_map (hf.comp hScale) hAsc] at h
  have hFun : (f ∘ (fun d : Fin n → ℝ => a • d)) ∘ ascendingGOEEigenvalue =
      (goeAscendingUnfoldedTuple : UpperEntries n → Fin n → ℝ) := by
    funext x i
    change b*(a*ascendingGOEEigenvalue x i/a) = b*ascendingGOEEigenvalue x i
    rw [mul_comm a, mul_div_cancel_right₀ _ (dysonOUScale_pos ht).ne']
  rw [hFun] at h
  exact h

/-- The exact OU normalization changes an additive microscopic coordinate
by at most its magnitude times half the added variance. -/
theorem abs_stationaryUnfolding_sub_of_additive {t v u A c : ℝ}
    (ht : 0 ≤ t) (hv : |v| ≤ A) (hu : |v-u| ≤ c) :
    |v/dysonOUScale t-u| ≤ c+A*t/2 := by
  let a := dysonOUScale t
  have ha : 0 < a := dysonOUScale_pos ht
  have ha₁ : 1 ≤ a := by
    change 1 ≤ Real.sqrt (1+t)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+t by linarith)
  have hSquare : a^2 = 1+t := Real.sq_sqrt (by positivity)
  have hDen : 2 ≤ a*(a+1) := by
    nlinarith only [ha₁,sq_nonneg (a-1)]
  have haInv : |1/a-1| ≤ t/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by simpa using ha₁)))]
    have hEq : -(1/a-1) = t/(a*(a+1)) := by
      have haPlus : 0 < a+1 := by positivity
      field_simp [ha.ne',haPlus.ne']
      nlinarith only [hSquare]
    rw [hEq]
    exact div_le_div_of_nonneg_left ht (by norm_num) hDen
  calc
    _ ≤ |v/a-v|+|v-u| := abs_sub_le _ _ _
    _ = |v| * |1/a-1| + |v-u| := by rw [show v/a-v = v*(1/a-1) by ring,abs_mul]
    _ ≤ A*(t/2)+c := add_le_add (mul_le_mul hv haInv (abs_nonneg _) ((abs_nonneg v).trans hv)) hu
    _ = _ := by ring

/-- The GOE band expectation in (7.31) is compared to the exact shifted
reference on the same carrier. The bound is uniform in the extra real
translation, since it cancels in every coordinate difference. -/
theorem norm_goeFourierBandExpectation_sub_coupled_le
    {k : ℕ} {Q : (Fin (k+1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQcompact : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧
      ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z Y : Ω → Fin n → ℝ} {t : ℝ}, 0 ≤ t →
      HasLaw Z (((goe n).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t • d)) P →
      AEMeasurable Y P → ∀ {shift : Ω → ℝ}, AEMeasurable shift P →
      ∀ (J : Finset (Fin (k+1) ↪ Fin n)),
      ∀ {c : ℝ}, 0 ≤ c → ∀ {good : Set Ω}, MeasurableSet good →
      (∀ᵐ w ∂P.restrict good, ∀ j ∈ J, ∀ i,
        |((n:ℝ)*semicircleDensity 0)*(Z w (j i)/dysonOUScale t)-
          (Y w (j i)+shift w)| ≤ c) →
      ∀ s, ‖goeUnfoldedFactorialExpectation J (goeFourierBandTupleTest Q χ) s-
        (∫ w, ∑ j ∈ J, goeFourierBandTupleTest Q χ (fun i => Y w (j i)+shift w+s) ∂P)‖ ≤
        (J.card:ℝ)*(L*c+2*B*P.real goodᶜ) := by
  obtain ⟨L,hLip⟩ := exists_lipschitzWith_goeFourierBandTupleTest hQ hQcompact hχ hχcompact
  obtain ⟨B,hB,hBound⟩ := exists_norm_goeFourierBandTupleTest_le hQ hQcompact hχ hχcompact
  refine ⟨L,B,L.coe_nonneg,hB,?_⟩
  intro n Ω _ P _ Z Y t ht hZ hY shift hShift J c hc good hGood hRow s
  let x (w : Ω) (i : Fin n) := ((n:ℝ)*semicircleDensity 0)*(Z w i/dysonOUScale t)
  let y (w : Ω) (i : Fin n) := Y w i+shift w
  let F := goeFourierBandTupleTest Q χ
  have hLaw : HasLaw x ((goe n).map goeAscendingUnfoldedTuple) P :=
    hasLaw_stationaryUnfolding_of_additiveGOE ht hZ
  have hy : AEMeasurable y P := AEMeasurable.of_eval fun i =>
    ((measurable_pi_apply i).comp_aemeasurable hY).add hShift
  let f (v : Fin n → ℝ) := ∑ j ∈ J, F (fun i => v (j i)+s)
  have hf : Measurable f := Finset.measurable_sum _ fun j _ =>
    hLip.continuous.measurable.comp (Measurable.of_eval fun i => (measurable_pi_apply (j i)).add_const _)
  have hRef : (∫ w, ∑ j ∈ J, F (fun i => x w (j i)+s) ∂P) =
      goeUnfoldedFactorialExpectation J F s := by
    change (∫ w, (f ∘ x) w ∂P) = _
    rw [hLaw.integral_comp hf.aestronglyMeasurable,
      integral_map (measurable_goeAscendingUnfoldedTuple n).aemeasurable hf.aestronglyMeasurable]
    rfl
  have h := norm_integral_shiftedBand_sub_le_of_ae_row_bound P hLaw.aemeasurable hy
    (aemeasurable_const (b:=s)) J hLip hBound hc hGood hRow
  rw [hRef] at h
  exact h

end LevyProbe
