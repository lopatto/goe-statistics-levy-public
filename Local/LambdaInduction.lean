module

public import Local.LambdaConditionalRate
public import Local.LambdaMinorGood

/-! The actual denominator iteration over all active pivots and deletion depths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Matrix

namespace LevyProbe

/-- The simultaneous denominator event over all deletion depths from `u` to the base. -/
def cavityDenominatorAllLevelsGood {α : ℝ} (p : Cutoffs α) {n : ℕ} (u : ℕ)
    (E η : ℝ) : Set (UpperIndex n → ℝ × ℝ) :=
  ⋂ k : {k : ℕ // u ≤ k ∧ k ≤ denominatorInductionDepth n},
    cavityDenominatorLevelGood p.toRemovalCutoff k.val E η (denominatorThreshold α n η k.val)

theorem measurableSet_cavityDenominatorAllLevelsGood {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (u : ℕ) (E η : ℝ) (hη : η ≠ 0) :
    MeasurableSet (cavityDenominatorAllLevelsGood p (n := n) u E η) :=
  MeasurableSet.iInter fun k => measurableSet_cavityDenominatorLevelGood p.toRemovalCutoff k.val E η _ hη

private theorem cavityDenominatorAllLevelsGood_subset_level {α : ℝ} (p : Cutoffs α) {n : ℕ}
    {u k : ℕ} (hu : u ≤ k) (hk : k ≤ denominatorInductionDepth n) (E η : ℝ) :
    cavityDenominatorAllLevelsGood p (n := n) u E η ⊆
      cavityDenominatorLevelGood p.toRemovalCutoff k E η (denominatorThreshold α n η k) :=
  fun _ hx => Set.mem_iInter.mp hx ⟨k, hu, hk⟩

private theorem cavityDenominatorAllLevelsGood_eq_inter {α : ℝ} (p : Cutoffs α) {n : ℕ}
    {u : ℕ} (hu : u < denominatorInductionDepth n) (E η : ℝ) :
    cavityDenominatorAllLevelsGood p (n := n) u E η =
      cavityDenominatorLevelGood p.toRemovalCutoff u E η (denominatorThreshold α n η u) ∩
        cavityDenominatorAllLevelsGood p (n := n) (u+1) E η := by
  ext x
  constructor
  · intro hx
    refine ⟨cavityDenominatorAllLevelsGood_subset_level p le_rfl hu.le E η hx, ?_⟩
    exact Set.mem_iInter.mpr fun k =>
      cavityDenominatorAllLevelsGood_subset_level p (u.le_succ.trans k.property.1) k.property.2 E η hx
  · intro hx
    refine Set.mem_iInter.mpr fun k => ?_
    by_cases hk : k.val = u
    · rw [hk]
      exact hx.1
    · exact Set.mem_iInter.mp hx.2 ⟨k, by have := k.property.1; omega, k.property.2⟩

private theorem cavityDenominatorAllLevelsGood_at_depth {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (E η : ℝ) (hη : 0 < η) :
    cavityDenominatorAllLevelsGood p (n := n) (denominatorInductionDepth n) E η = univ := by
  apply eq_univ_of_forall
  intro x
  refine Set.mem_iInter.mpr fun k => ?_
  rw [show k.val = denominatorInductionDepth n from le_antisymm k.property.2 k.property.1,
    denominatorThreshold_at_depth, cavityDenominatorLevelGood_eq_univ_of_height p.toRemovalCutoff _ E η η hη le_rfl]
  exact mem_univ x

private theorem cavityDenominatorLevelGood_mono {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (u : ℕ) (E η : ℝ) {a b : ℝ} (hab : a ≤ b) :
    cavityDenominatorLevelGood p.toRemovalCutoff (n := n) u E η b ⊆ cavityDenominatorLevelGood p.toRemovalCutoff u E η a := by
  intro x hx
  refine Set.mem_iInter.mpr fun I => Set.mem_iInter.mpr fun i => ?_
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp hx I) i
  exact ⟨hab.trans h.1, hab.trans h.2.1, hab.trans h.2.2⟩

private theorem measureReal_cavityDenominatorLevelGood_compl_le {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (P : Measure (UpperIndex n → ℝ × ℝ)) [IsFiniteMeasure P]
    (u : ℕ) (E η ℓ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (I : Finset (Fin n)), I.card = u → ∀ i ∉ I,
      P.real (cavityDenominatorsGood p.toRemovalCutoff I i E η ℓ)ᶜ ≤ d) :
    P.real (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) u E η ℓ)ᶜ ≤ (n : ℝ)^(u+1)*d := by
  let J := {q : ({I : Finset (Fin n) // I.card = u} × Fin n) // q.2 ∉ q.1.1}
  let B (q : J) := (cavityDenominatorsGood p.toRemovalCutoff q.val.1.val q.val.2 E η ℓ)ᶜ
  have hSet : (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) u E η ℓ)ᶜ = ⋃ q : J, B q := by
    ext x
    simp only [cavityDenominatorLevelGood, compl_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨I,i,hi⟩
      exact ⟨⟨(I,i),i.property⟩,hi⟩
    · rintro ⟨q,hq⟩
      exact ⟨q.val.1,⟨q.val.2,q.property⟩,hq⟩
  rw [hSet]
  calc
    _ ≤ ∑ q : J, P.real (B q) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _q : J, d := Finset.sum_le_sum fun q _ =>
      h q.val.1.val q.val.1.property q.val.2 q.property
    _ = (Fintype.card J : ℝ)*d := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ)^(u+1)*d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_denominator_pivot_minor_pairs_le n u) hd

private theorem exp_log_le_of_scale_le {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (-L^2/a) ≤ Real.exp (-L^2/b) := by
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) ha hab

/-- `lambda1lambda2` and `lambda3` combined for the actual pivot and its true minor. -/
theorem eventually_measureReal_cavityDenominatorsGood_compl_le {α ϖ ε : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < 1/2) (hϖν : ϖ < p.ν) (hε : 0 < ε) :
    ∃ C ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ E η : ℝ, 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      ε ≤ (∫ x, (traceResolvent x E η).im ∂removedLaw p law n) →
      (∫ x, (traceResolvent x E η).im ∂removedLaw p law n) ≤ ε⁻¹ →
      ∀ u < denominatorInductionDepth n, ∀ (I : Finset (Fin n)), I.card = u → ∀ i ∉ I,
        (coupledUpperPairs law n).real
          (cavityDenominatorsGood p.toRemovalCutoff I i E η (denominatorThreshold α n η u))ᶜ ≤
        (coupledUpperPairs law n).real (cavityDenominatorAllLevelsGood p (n := n) (u+1) E η)ᶜ +
          C*Real.exp (-(Real.log n)^2/C) := by
  obtain ⟨C₀,hC₀,hFixed⟩ := eventually_active_fixedMinor_triple_tail.{0} hα p law hϖ₀ hϖ hϖν
    (show 0 < ε/2 by positivity) (show 0 < 2/ε by positivity)
  let C := max (3*C₀+2) (max C₀ 1)
  have hC : 1 ≤ C := (le_max_right C₀ 1).trans (le_max_right _ _)
  have hC₀C : C₀ ≤ C := (le_max_left C₀ 1).trans (le_max_right _ _)
  let _ : IsProbabilityMeasure law.joint := law.probability
  refine ⟨C,hC,?_⟩
  let hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hFixed, eventually_activeMinor_size_ge_half,
    eventually_denominatorTrace_transfer_error_le hϖ (show 0 < ε/2 by positivity),
    eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop (1 : ℝ)]
    with n hFixed hSize hErr hN hL
  intro E η hη hHeight hTrLo hTrHi u hu I hI i hi
  let J := insert i I
  let σ := denominatorThreshold α n η (u+1)
  let G := lambdaConditionalMinorGood p I i E η (ε/2) (2/ε) σ
  have hσ : 0 < σ := (denominatorThreshold_bounds hα (zero_lt_one.trans_le hL) hη (u+1)).1
  have hJ : J.card = u+1 := (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ hI)
  have hCap : (n : ℝ)/2 ≤ (Fintype.card (ActiveSites J) : ℝ) := by
    rw [card_activeSites, hJ]
    exact hSize u hu.le
  have hToo : Fintype.card (ActiveSites J) ≤ n := by
    rw [card_activeSites]
    exact Nat.sub_le ..
  have hGm := measurableSet_lambdaConditionalMinorGood p I i E η (ε/2) (2/ε) σ hη.ne'
  have hAveraged := measureReal_cavityDenominatorsGood_compl_le_of_minor_bounds p law I i E η
    (denominatorThreshold α n η u) hη.ne' hGm
    (C := C₀*Real.exp (-(Real.log n)^2/C₀)) (by positivity) (fun m hm => by
      let A := conditionalMinorCovariance p I i E η m
      change (ε/2)*(n : ℝ) ≤ A.trace ∧ A.trace ≤ (2/ε)*(n : ℝ) ∧ ∀ j, A j j ≤ σ⁻¹ at hm
      exact hFixed η hη hHeight u hu hToo hCap A
        (activeMinorImaginaryMatrix_posSemidef _ _ E η hη)
        (activeMinorImaginaryMatrix_diag_le _ _ E η hη) hm.2.2 hm.1 hm.2.1
        (activeMinorImaginaryMatrix_sum_sq_le _ _ E η hη))
  have hMinor := measureReal_lambdaConditionalMinorGood_compl_le p law (Nat.succ_le_iff.mp hN)
    I i E η ε σ hη hε hσ hTrLo hTrHi (by
      change 2*(J.card : ℝ)/((n : ℝ)*η) + 4*Real.log n/(Real.sqrt n*η) ≤ ε/2
      rw [hJ,Nat.cast_add,Nat.cast_one]
      exact hErr u hu.le η hη hHeight)
  have hStep : (coupledUpperPairs law n).real
      (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) J.card E η σ)ᶜ ≤
      (coupledUpperPairs law n).real (cavityDenominatorAllLevelsGood p (n := n) (u+1) E η)ᶜ := by
    rw [hJ]
    exact measureReal_mono (compl_subset_compl.mpr
      (cavityDenominatorAllLevelsGood_subset_level p le_rfl (Nat.succ_le_of_lt hu) E η))
  have hExp₀ := exp_log_le_of_scale_le (L := Real.log n) hC₀ hC₀C
  have hExp₁ : Real.exp (-(Real.log n)^2) ≤ Real.exp (-(Real.log n)^2/C) := by
    simpa only [div_one] using exp_log_le_of_scale_le (L := Real.log n) zero_lt_one hC
  refine hAveraged.trans ((add_le_add le_rfl hMinor).trans ?_)
  calc
    _ ≤ 3*(C₀*Real.exp (-(Real.log n)^2/C)) +
        ((coupledUpperPairs law n).real (cavityDenominatorAllLevelsGood p (n := n) (u+1) E η)ᶜ +
          2*Real.exp (-(Real.log n)^2/C)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp₀ hC₀.le) (by norm_num))
        (add_le_add hStep (mul_le_mul_of_nonneg_left hExp₁ (by norm_num)))
    _ ≤ _ := by
      have hC' : (3*C₀+2)*Real.exp (-(Real.log n)^2/C) ≤ C*Real.exp (-(Real.log n)^2/C) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
      linarith only [hC']

/-- `lambdaestimate`: the single-site three-denominator event holds with superpolynomial
probability uniformly over the allowed heights when the mean imaginary trace is bounded. -/
theorem eventually_measureReal_lambda_compl_le {α ϖ ε : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < 1/2) (hϖν : ϖ < p.ν) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ E η : ℝ, 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      ε ≤ (∫ x, (traceResolvent x E η).im ∂removedLaw p law n) →
      (∫ x, (traceResolvent x E η).im ∂removedLaw p law n) ≤ ε⁻¹ →
        (coupledUpperPairs law n).real
          (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ((Real.log n)^(-30/(α-1))))ᶜ ≤
          C*Real.exp (-(Real.log n)^2/C) := by
  obtain ⟨C,hC,hStep⟩ := eventually_measureReal_cavityDenominatorsGood_compl_le hα p law hϖ₀ hϖ hϖν hε
  let hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let _ : IsProbabilityMeasure law.joint := law.probability
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hStep,eventually_denominatorFailure_zero_le hC,
    eventually_denominatorThreshold_zero_ge hα hϖ₀, eventually_ge_atTop (1 : ℕ),
    hLog.eventually_ge_atTop (1 : ℝ)] with n hStep hInd hThreshold hN hL
  intro E η hη hHeight hTrLo hTrHi
  let Q := coupledUpperPairs law n
  let F (u : ℕ) := cavityDenominatorAllLevelsGood p (n := n) u E η
  let P (u : ℕ) := Q.real (F u)ᶜ
  have hP (u : ℕ) : 0 ≤ P u := measureReal_nonneg
  have hBase : P (denominatorInductionDepth n) ≤ 0 := by
    simp [P,F,cavityDenominatorAllLevelsGood_at_depth p E η hη]
  have hRecur (u : ℕ) (hu : u < denominatorInductionDepth n) :
      P u ≤ 3*(n : ℝ)^(u+2)*P (u+1) + 3*C*(n : ℝ)^(u+2)*Real.exp (-(Real.log n)^2/C) := by
    let tail := C*Real.exp (-(Real.log n)^2/C)
    have hPivot (I : Finset (Fin n)) (hI : I.card = u) (i : Fin n) (hi : i ∉ I) :=
      hStep E η hη hHeight hTrLo hTrHi u hu I hI i hi
    have hd : 0 ≤ P (u+1)+tail := add_nonneg (hP _) (by positivity)
    have hLevel := measureReal_cavityDenominatorLevelGood_compl_le p Q u E η
      (denominatorThreshold α n η u) hd hPivot
    have hn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hN
    have hCount : (n : ℝ)^(u+1) ≤ (n : ℝ)^(u+2) := by
      rw [show u+2 = (u+1)+1 by omega,pow_succ]
      exact le_mul_of_one_le_right (by positivity) hn
    have hPow : 1 ≤ (n : ℝ)^(u+2) := one_le_pow₀ hn
    calc
      P u ≤ Q.real (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) u E η (denominatorThreshold α n η u))ᶜ +
        P (u+1) := by
          unfold P F
          rw [cavityDenominatorAllLevelsGood_eq_inter p hu, compl_inter]
          exact measureReal_union_le _ _
      _ ≤ (n : ℝ)^(u+2)*(P (u+1)+tail)+P (u+1) :=
        add_le_add (hLevel.trans (mul_le_mul_of_nonneg_right hCount hd)) le_rfl
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_right hPow (hP (u+1))
        have ht : 0 ≤ (n : ℝ)^(u+2)*tail := by positivity
        dsimp only [tail] at ht ⊢
        nlinarith only [hp,ht, mul_nonneg (show 0 ≤ (n : ℝ)^(u+2) by positivity) (hP (u+1))]
  have hZero := hInd P hP hBase hRecur
  have hℓ : (Real.log n)^(-30/(α-1)) ≤ denominatorThreshold α n η 0 := by
    refine (Real.rpow_le_rpow_of_exponent_le hL ?_).trans (hThreshold η hη hHeight)
    exact div_le_div_of_nonneg_right (by norm_num) (sub_nonneg.mpr hα.1.le)
  have hGood : F 0 ⊆ cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ((Real.log n)^(-30/(α-1))) :=
    (cavityDenominatorAllLevelsGood_subset_level p le_rfl (Nat.zero_le _) E η).trans
      (cavityDenominatorLevelGood_mono p 0 E η hℓ)
  refine (measureReal_mono (compl_subset_compl.mpr hGood)).trans (hZero.trans ?_)
  exact le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith only [hC])

end LevyProbe
