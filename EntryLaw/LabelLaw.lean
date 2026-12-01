module

public import EntryLaw.ConditionalMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Label conditioning and the independence of its coordinate laws. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `chipsi`: the category between the two cutoffs. -/
def middleCutoff (s R : ℝ) : Set ℝ := {x | s ≤ |x| ∧ |x| < R}

/-- `chipsi`: the event defining a prescribed large-entry label. -/
def labelEntrySet (R : ℝ) (b : Bool) : Set ℝ :=
  if b then (belowCutoff R)ᶜ else belowCutoff R

/-- `chipsi`: each entry label is Borel. -/
theorem measurableSet_labelEntrySet (R : ℝ) (b : Bool) : MeasurableSet (labelEntrySet R b) := by
  cases b <;> simp [labelEntrySet, measurableSet_belowCutoff, (measurableSet_belowCutoff R).compl]

/-- `chipsi`: eventually every entry category has strictly positive probability.
The threshold depends on the fixed entry law. -/
theorem eventually_scaledEntryLaw_category_pos {α : ℝ} (hα : 0 < α)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop,
      let μ := scaledEntryLaw law n
      let s := (n : ℝ) ^ (-p.ν)
      let R := (n : ℝ) ^ (-p.ρ)
      0 < μ (belowCutoff s) ∧ 0 < μ (middleCutoff s R) ∧ 0 < μ (belowCutoff R)ᶜ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, htail⟩ := scaledEntryLaw_tail_bounds hα law
  have hν : p.ν < 1 / α := by linarith [p.ν_eq, p.b_pos]
  have hνρ : 0 < (p.ν - p.ρ) * α := mul_pos (sub_pos.mpr p.ρ_lt_ν) hα
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((p.ν - p.ρ) * α)) atTop atTop :=
    (tendsto_rpow_atTop hνρ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_half_le_scaledEntryLaw_real_cutoff hα hν law,
    hlim.eventually (eventually_ge_atTop ((4 * c₂) / c₁))]
    with n hn hsmall hgap
  let μ := scaledEntryLaw law n
  let s := (n : ℝ) ^ (-p.ν)
  let R := (n : ℝ) ^ (-p.ρ)
  let A := (n : ℝ) * s ^ α
  let B := (n : ℝ) * R ^ α
  let D := (n : ℝ) ^ ((p.ν - p.ρ) * α)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs : 0 < s := Real.rpow_pos_of_pos hn' _
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hsr : s ≤ R := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [p.ρ_lt_ν])
  have hA : 1 ≤ A := by
    have hνα : p.ν * α < 1 := (lt_div_iff₀ hα).mp hν
    have hpow : A = (n : ℝ) ^ (1 - p.ν * α) := by
      dsimp only [A, s]
      rw [← Real.rpow_mul hn'.le]
      conv_lhs =>
        lhs
        rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']
      congr 1
      ring
    rw [hpow]
    exact Real.one_le_rpow hn1 (sub_nonneg.mpr hνα.le)
  have hBA : B = A * D := by
    dsimp only [B, A, D, s, R]
    rw [← Real.rpow_mul hn'.le, ← Real.rpow_mul hn'.le, mul_assoc, ← Real.rpow_add hn']
    congr 2
    ring
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := mul_pos hn' (Real.rpow_pos_of_pos hR α)
  have hpos_small : 0 < μ.real (belowCutoff s) := (by norm_num : 0 < (1/2:ℝ)).trans_le hsmall
  have hpos_large : 0 < μ.real {x | R ≤ |x|} :=
    (div_pos hc₁ (by positivity)).trans_le (htail n hn R hR.le).1
  have hpos_mid : 0 < μ.real (middleCutoff s R) := by
    have hset : middleCutoff s R = {x | s ≤ |x|} \ {x | R ≤ |x|} := by
      ext x
      simp [middleCutoff, not_le]
    rw [hset, measureReal_sdiff (fun x hx => hsr.trans (show R ≤ |x| from hx))
      (measurableSet_le measurable_const (by fun_prop))]
    apply sub_pos.mpr
    have hlow : c₁ / (2 * A) ≤ μ.real {x | s ≤ |x|} :=
      (div_le_div_of_nonneg_left hc₁.le (by positivity)
        (show A + 1 ≤ 2 * A by linarith)).trans (htail n hn s hs.le).1
    have hhigh : μ.real {x | R ≤ |x|} ≤ c₁ / (4 * A) := by
      refine (htail n hn R hR.le).2.trans ?_
      change c₂ / (B + 1) ≤ c₁ / (4 * A)
      calc
        c₂ / (B + 1) ≤ c₂ / B := div_le_div_of_nonneg_left hc₂.le hBpos (by linarith)
        _ ≤ c₁ / (4 * A) := by
          rw [div_le_div_iff₀ hBpos (by positivity), hBA]
          have hD : 4 * c₂ ≤ c₁ * D := by
            have h := (div_le_iff₀ hc₁).mp (show (4 * c₂) / c₁ ≤ D from hgap)
            simpa only [mul_comm] using h
          calc
            c₂ * (4 * A) = A * (4 * c₂) := by ring
            _ ≤ A * (c₁ * D) := mul_le_mul_of_nonneg_left hD hApos.le
            _ = _ := by ring
    refine hhigh.trans_lt (lt_of_lt_of_le ?_ hlow)
    exact div_lt_div_of_pos_left hc₁ (by positivity) (by nlinarith)
  have hcompl : (belowCutoff R)ᶜ = {x : ℝ | R ≤ |x|} := by
    ext x
    simp [not_lt]
  exact ⟨(ENNReal.toReal_pos_iff.mp hpos_small).1,
    (ENNReal.toReal_pos_iff.mp hpos_mid).1,
    hcompl ▸ (ENNReal.toReal_pos_iff.mp hpos_large).1⟩

/-- `hsumabc`: a finite product conditioned on a measurable rectangle factors into
the coordinate-wise conditional laws. -/
theorem cond_pi_eq_pi_cond {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (hpos : ∀ i, μ i (s i) ≠ 0) :
    cond (Measure.pi μ) (Set.univ.pi s) = Measure.pi (fun i => cond (μ i) (s i)) := by
  classical
  let _ : ∀ i, IsProbabilityMeasure (cond (μ i) (s i)) :=
    fun i => cond_isProbabilityMeasure (hpos i)
  refine (Measure.pi_eq (μ := fun i => cond (μ i) (s i)) ?_).symm
  intro t _
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib]
  simp only [Measure.pi_pi]
  simp_rw [cond_apply (hs _)]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  exact fun i _ j _ _ => Or.inl (hpos i)

/-- `hsumabc`: a fixed label is exactly a rectangular entry event with no condition
on the independent Gaussian array. -/
theorem labelClass_eq_rectangle {α : ℝ} (p : Cutoffs α) {n : ℕ} (label : UpperIndex n → Bool) :
    labelClass p label =
      (Set.univ.pi (fun i => labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i))) ×ˢ Set.univ := by
  ext xw
  simp only [labelClass, mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_univ_pi,
    Real.rpow_eq_pow]
  apply forall_congr'
  intro i
  cases label i <;> simp [labelEntrySet, not_le, not_lt]

/-- `hsumabc`: under `conditionalLabelLaw`, the entry coordinates have their
conditional product law and the independent GOE is unaffected. -/
theorem conditionalLabelLaw_eq_pi_prod {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool)
    (hpos : ∀ i, scaledEntryLaw law n (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)) ≠ 0) :
    conditionalLabelLaw p law label =
      (Measure.pi (fun i => cond (scaledEntryLaw law n)
        (labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)))).prod (goe n) := by
  let s := fun i => labelEntrySet ((n : ℝ) ^ (-p.ρ)) (label i)
  dsimp only [conditionalLabelLaw, jointWithGOE]
  rw [labelClass_eq_rectangle, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_smul_left]
  change (cond (levySequence law n) (Set.univ.pi s)).prod (goe n) = _
  unfold levySequence
  rw [cond_pi_eq_pi_cond _ _ (fun i => measurableSet_labelEntrySet _ (label i)) hpos]

end LevyProbe
