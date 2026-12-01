module

public import Gaussian.LSYAuxiliaryGOEFourierPower
public import Gaussian.FactorialCouplingObservedBandExpectation

/-! The actual short GOE comparison at the original uncut real factorial test. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The real part of the auxiliary comparison retains the exact
stationary law, the same native central ranks and the original full
factorial count on the exceptional event. -/
theorem norm_factorialTest_goe_sub_native_band_le_of_row
    {n k w : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z Y : Ω → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hZ : HasLaw Z (((goe n).map ascendingGOEEigenvalue).map
      (fun d => dysonOUScale t • d)) P)
    (hY : AEMeasurable Y P) {shift : Ω → ℝ} (hShift : AEMeasurable shift P)
    {F : (Fin (k+1) → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {B c S : ℝ} (hB : ∀ u, ‖F u‖ ≤ B) (hc : 0 ≤ c)
    (hSupport : ∀ u i, S < |u i| → F u = 0)
    {good : Set Ω} (hGood : MeasurableSet good) :
    let J := goeCentralLabelTuples n k w
    let x (p : Ω) (i : Fin n) := (n:ℝ)*semicircleDensity 0*(Z p i/dysonOUScale t)
    let y (p : Ω) (i : Fin n) := Y p i+shift p
    (∀ᵐ p ∂P.restrict good,
      (∀ i : Fin n, (i.val+w < n/2 ∨ n/2+w < i.val) → S < |x p i|) ∧
      ∀ j ∈ J, ∀ i, |x p (j i)-y p (j i)| ≤ c) →
    ‖factorialTest (goe n) 0 (semicircleDensity 0) F-
      (∫ p, ∑ j ∈ J, F (fun i => y p (j i)) ∂P)‖ ≤
      (J.card:ℝ)*(L:ℝ)*c+2*(n:ℝ)^(k+1)*B*P.real goodᶜ := by
  intro J x y hLocal
  let sites : Finset (Fin n) := Finset.univ.filter fun i => n/2 ≤ i.val+w ∧ i.val ≤ n/2+w
  have hJ : orderedFactorialBand (k+1) sites = J := by
    ext j
    simp [orderedFactorialBand,sites,J,goeCentralLabelTuples]
  have hLaw : HasLaw x ((goe n).map goeAscendingUnfoldedTuple) P :=
    hasLaw_stationaryUnfolding_of_additiveGOE ht hZ
  have hy : AEMeasurable y P := AEMeasurable.of_eval fun i =>
    ((measurable_pi_apply i).comp_aemeasurable hY).add hShift
  let a := (J.card:ℝ)*(L:ℝ)*c
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hLoc : ∀ᵐ p ∂P.restrict good,
      ‖(∑ j : Fin (k+1) ↪ Fin n, F (fun i => x p (j i)))-
        (∑ j ∈ orderedFactorialBand (k+1) sites, F (fun i => y p (j i)))‖ ≤ a := by
    filter_upwards [hLocal] with p hp
    have hOutside : ∀ i ∉ sites, S < |x p i| := by
      intro i hi
      apply hp.1
      simp only [sites,Finset.mem_filter,Finset.mem_univ,true_and,not_and_or,not_le] at hi
      exact hi
    rw [sum_orderedFactorialSum_eq_band_of_outside sites (x p) hSupport hOutside,hJ,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ J, ‖F (fun i => x p (j i))-F (fun i => y p (j i))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, (L:ℝ)*c := Finset.sum_le_sum fun j hj => by
        have hGap : ‖(fun i => x p (j i))-(fun i => y p (j i))‖ ≤ c := by
          apply (pi_norm_le_iff_of_nonneg hc).2
          intro i
          change ‖x p (j i)-y p (j i)‖ ≤ c
          rw [Real.norm_eq_abs]
          exact hp.2 j hj i
        have h := hLip.dist_le_mul (fun i => x p (j i)) (fun i => y p (j i))
        rw [dist_eq_norm,dist_eq_norm] at h
        exact h.trans (mul_le_mul_of_nonneg_left hGap L.coe_nonneg)
      _ = a := by rw [Finset.sum_const,nsmul_eq_mul]; dsimp only [a]; ring
  have h := norm_integral_orderedFactorialSum_sub_band_le_of_ae_good_bound P
    hLaw.aemeasurable hy sites hLip.continuous hB ha hGood hLoc
  simp only [hJ] at h
  let G (v : Fin n → ℝ) := ∑ j : Fin (k+1) ↪ Fin n, F (fun i => v (j i))
  have hG : Measurable G := Finset.measurable_sum _ fun j _ =>
    hLip.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (j i))
  have hFull : (∫ p, G (x p) ∂P) = factorialTest (goe n) 0 (semicircleDensity 0) F := by
    change (∫ p, (G ∘ x) p ∂P) = _
    rw [hLaw.integral_comp hG.aestronglyMeasurable,
      integral_map (measurable_goeAscendingUnfoldedTuple n).aemeasurable hG.aestronglyMeasurable]
    rw [factorialTest_eq_integral_of_hasLaw_ascending
      (hasLaw_map (continuous_ascendingGOEEigenvalues n).measurable.aemeasurable)
      0 (semicircleDensity 0) hLip.continuous.measurable hB]
    simp only [G,goeAscendingUnfoldedTuple,Pi.smul_apply,smul_eq_mul,sub_zero]
  change ‖(∫ p, G (x p) ∂P)-(∫ p, ∑ j ∈ J, F (fun i => y p (j i)) ∂P)‖ ≤ _ at h
  rw [hFull] at h
  exact h.trans_eq (by dsimp only [a]; ring)

/-- The true stationary GOE law localizes all fixed compact tests to
the central ranks, on a measurable event on the auxiliary carrier. -/
theorem eventually_lsy_stationaryUnfolding_support
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (S D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let w := ⌊(n:ℝ)^δ⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {x : Ω → Fin n → ℝ},
      HasLaw x ((goe n).map goeAscendingUnfoldedTuple) P →
      ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ (n:ℝ)^(-D) ∧
        ∀ᵐ p ∂P.restrict badᶜ, ∀ i : Fin n, (i.val+w < n/2 ∨ n/2+w < i.val) → S < |x p i| := by
  obtain ⟨c,hc,hSmall⟩ := exists_eventually_measureReal_goeUnfoldedCentralLabelFailure_le hδ hδ'
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower := ((tendsto_rpow_atTop hδ).comp hCast).eventually_ge_atTop (S/c)
  filter_upwards [hSmall D,hPower] with n hSmall hPower
  intro w Ω _ P _ x hLaw
  let U := goeCentralLabelFailure n (n/2) w S
  have hU : MeasurableSet U := measurableSet_goeCentralLabelFailure n _ _ _
  let X := hLaw.aemeasurable.mk x
  have hX : Measurable X := hLaw.aemeasurable.measurable_mk
  have hEq : x =ᵐ[P] X := hLaw.aemeasurable.ae_eq_mk
  let bad := X ⁻¹' U
  have hBad : MeasurableSet bad := hX hU
  have hRadius : S ≤ c*(n:ℝ)^δ := by
    change S/c ≤ (n:ℝ)^δ at hPower
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp hPower
  refine ⟨bad,hBad,?_,?_⟩
  · calc
      P.real bad = (P.map X).real U := (map_measureReal_apply hX hU).symm
      _ = (goe n).real (goeAscendingUnfoldedTuple ⁻¹' U) := by
        rw [← Measure.map_congr hEq,hLaw.map_eq,map_measureReal_apply (measurable_goeAscendingUnfoldedTuple n) hU]
      _ ≤ _ := (measureReal_mono (fun _ hy => by
        obtain ⟨i,hi,hyi⟩ := hy
        exact ⟨i,hi,hyi.trans hRadius⟩)).trans hSmall
  · filter_upwards [ae_restrict_mem hBad.compl,ae_mono Measure.restrict_le_self hEq] with p hp hpx
    intro i hi
    apply lt_of_not_ge
    intro hBadI
    apply hp
    exact ⟨i,hi,(congrFun hpx i) ▸ hBadI⟩

/-- With the actual stationary auxiliary law, the compact support event
is supplied automatically from GOE rigidity. The localized error loses
only the central tuple count, while the complementary event retains the
full ambient factorial count. -/
theorem eventually_norm_factorialTest_goe_sub_native_band_power
    {k : ℕ} {δ r A B S D : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hA : 0 ≤ A)
    {F : (Fin (k+1) → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    (hB : ∀ u, ‖F u‖ ≤ B) (hSupport : ∀ u i, S < |u i| → F u = 0) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let w := ⌊N^δ⌋₊
      let J := goeCentralLabelTuples n k w
      let γ := (k+1:ℕ)*δ
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z Y : Ω → Fin n → ℝ} {t : ℝ}, 0 ≤ t →
      HasLaw Z (((goe n).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t • d)) P →
      AEMeasurable Y P → ∀ {shift : Ω → ℝ}, AEMeasurable shift P →
      ∀ {good : Set Ω}, MeasurableSet good → P.real goodᶜ ≤ N^(-D) →
      (∀ᵐ p ∂P.restrict good, ∀ j ∈ J, ∀ i,
        |N*semicircleDensity 0*(Z p (j i)/dysonOUScale t)-(Y p (j i)+shift p)| ≤ A*N^(-r)) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) F-
        (∫ p, ∑ j ∈ J, F (fun i => Y p (j i)+shift p) ∂P)‖ ≤
        (3:ℝ)^(k+1)*(L:ℝ)*A*N^(γ-r)+4*B*N^((k+1:ℕ)-D) := by
  filter_upwards [eventually_lsy_stationaryUnfolding_support hδ hδ' S D,eventually_gt_atTop (0:ℕ)]
    with n hSupportEvent hn
  intro N w J γ Ω _ P _ Z Y t ht hZ hY shift hShift good hGood hTail hRow
  let x (p : Ω) (i : Fin n) := N*semicircleDensity 0*(Z p i/dysonOUScale t)
  have hx : HasLaw x ((goe n).map goeAscendingUnfoldedTuple) P :=
    hasLaw_stationaryUnfolding_of_additiveGOE ht hZ
  obtain ⟨bad,hBad,hBadTail,hOut⟩ := hSupportEvent hx
  let G := good ∩ badᶜ
  have hG : MeasurableSet G := hGood.inter hBad.compl
  have hTailG : P.real Gᶜ ≤ 2*N^(-D) := by
    rw [show Gᶜ = goodᶜ ∪ bad by simp [G]]
    exact (measureReal_union_le _ _).trans ((add_le_add hTail hBadTail).trans_eq (by ring))
  have hLocal : ∀ᵐ p ∂P.restrict G,
      (∀ i : Fin n, (i.val+w < n/2 ∨ n/2+w < i.val) → S < |x p i|) ∧
      ∀ j ∈ J, ∀ i, |x p (j i)-(Y p (j i)+shift p)| ≤ A*N^(-r) := by
    filter_upwards [ae_mono (Measure.restrict_mono (inter_subset_left : G ⊆ good) le_rfl) hRow,
      ae_mono (Measure.restrict_mono (inter_subset_right : G ⊆ badᶜ) le_rfl) hOut] with p hRow hOut
    exact ⟨hOut,hRow⟩
  have hC : 0 ≤ A*N^(-r) := by dsimp only [N]; positivity
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBound := norm_factorialTest_goe_sub_native_band_le_of_row ht hZ hY hShift hLip hB hC
    hSupport hG hLocal
  have hCard : (J.card:ℝ) ≤ 3^(k+1)*N^γ := cast_card_goeCentralLabelTuples_le hn hδ.le
  have hN : 0 < N := Nat.cast_pos.mpr hn
  refine hBound.trans ?_
  calc
    _ ≤ (3^(k+1)*N^γ)*(L:ℝ)*(A*N^(-r))+2*N^(k+1)*B*(2*N^(-D)) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard L.coe_nonneg) hC)
        (mul_le_mul_of_nonneg_left hTailG (by dsimp only [N]; positivity))
    _ = 3^(k+1)*(L:ℝ)*A*(N^γ*N^(-r))+4*B*(N^(k+1)*N^(-D)) := by ring
    _ = _ := by
      have hPow₁ : N^γ*N^(-r) = N^(γ-r) := by
        rw [← Real.rpow_add hN,sub_eq_add_neg]
      have hPow₂ : N^(k+1)*N^(-D) = N^((k+1:ℕ)-D) := by
        rw [← Real.rpow_natCast N (k+1),← Real.rpow_add hN,sub_eq_add_neg]
      rw [hPow₁,hPow₂]

end LevyProbe
