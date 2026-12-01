module

public import EntryLaw.LabelAveraging
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Tail bound for the number of large labels, counting both directions of symmetry. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Count coordinates belonging to a fixed set. -/
def countHits {ι Ω : Type*} [Fintype ι] (s : Set Ω) (x : ι → Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x i ∈ s).card

private theorem countHits_real_eq_sum {ι Ω : Type*} [Fintype ι] (s : Set Ω) (x : ι → Ω) :
    (countHits s x : ℝ) = ∑ i, s.indicator (fun _ => (1 : ℝ)) (x i) := by
  classical
  unfold countHits
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ∈ s <;> simp [h]

/-- The real-valued count is measurable when the coordinate event is measurable. -/
theorem measurable_countHits_real {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) : Measurable (fun x : ι → Ω => (countHits s x : ℝ)) := by
  classical
  simp_rw [countHits_real_eq_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hs).comp (measurable_pi_apply i)

private theorem integral_exp_indicator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    (∫ x, Real.exp (s.indicator (fun _ => (1 : ℝ)) x) ∂μ) = 1 + (Real.exp 1 - 1) * μ.real s := by
  classical
  have hfun : (fun x => Real.exp (s.indicator (fun _ => (1 : ℝ)) x)) =
      fun x => 1 + s.indicator (fun _ => Real.exp 1 - 1) x := by
    funext x
    by_cases h : x ∈ s <;> simp [h]
  rw [hfun, integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const, integral_indicator_const _ hs, probReal_univ, one_smul, smul_eq_mul, mul_comm]

/-- `gvcompare`: exponential Markov bound for an independent coordinate count. -/
theorem measureReal_countHits_gt_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (a : ℝ) :
    (Measure.pi (fun _ : ι => μ)).real {x | a < (countHits s x : ℝ)} ≤
      Real.exp ((Fintype.card ι : ℝ) * ((Real.exp 1 - 1) * μ.real s) - a) := by
  classical
  let P := Measure.pi (fun _ : ι => μ)
  let f (x : ι → Ω) := Real.exp (countHits s x)
  let b := (Real.exp 1 - 1) * μ.real s
  have hb : 0 ≤ b :=
    mul_nonneg (sub_nonneg.mpr (by simp)) measureReal_nonneg
  have hint : Integrable f P := by
    refine (integrable_const (Real.exp (Fintype.card ι))).mono'
      (Real.continuous_exp.measurable.comp (measurable_countHits_real hs)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset ι) (fun i => x i ∈ s))
  have hmgf : (∫ x, f x ∂P) ≤ Real.exp ((Fintype.card ι : ℝ) * b) := by
    simp only [f]
    simp_rw [countHits_real_eq_sum, Real.exp_sum]
    unfold P
    rw [integral_fintype_prod_eq_pow (ι := ι) (fun x : Ω =>
      Real.exp (s.indicator (fun _ => (1 : ℝ)) x)), integral_exp_indicator μ hs, Real.exp_nat_mul]
    change (1 + b) ^ Fintype.card ι ≤ _
    apply pow_le_pow_left₀ (by linarith)
    simpa only [add_comm] using Real.add_one_le_exp b
  have hsub : {x : ι → Ω | a < (countHits s x : ℝ)} ⊆ {x | Real.exp a ≤ f x} := by
    intro x hx
    exact Real.exp_le_exp.mpr (show a ≤ (countHits s x : ℝ) from hx.le)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (Real.exp_pos (countHits s x)).le) hint (Real.exp a)
  calc
    P.real {x | a < (countHits s x : ℝ)} ≤ P.real {x | Real.exp a ≤ f x} :=
      measureReal_mono hsub
    _ ≤ Real.exp ((Fintype.card ι : ℝ) * b) / Real.exp a := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [mul_comm]
      exact hmark.trans hmgf
    _ = _ := (Real.exp_sub _ _).symm

/-- `gvcompare`: count all large labels in the symmetric matrix, including both
off-diagonal copies. -/
def symmetricLabelCount {n : ℕ} (label : UpperIndex n → Bool) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    label ⟨(min ij.1 ij.2, max ij.1 ij.2),
      (min_le_left ..).trans (le_max_left ..)⟩).card

/-- `gvcompare`: symmetric copying increases the count by at most a factor of two. -/
theorem symmetricLabelCount_le_two_upper {n : ℕ} (label : UpperIndex n → Bool) :
    symmetricLabelCount label ≤ 2 * (Finset.univ.filter fun i => label i).card := by
  classical
  let g (ij : Fin n × Fin n) : UpperIndex n × Bool :=
    (⟨(min ij.1 ij.2, max ij.1 ij.2), (min_le_left ..).trans (le_max_left ..)⟩, decide (ij.1 ≤ ij.2))
  let h (x : UpperIndex n × Bool) : Fin n × Fin n :=
    if x.2 then x.1.val else Prod.swap x.1.val
  have hinj : Function.Injective g := by
    apply Function.LeftInverse.injective (g := h)
    intro ij
    rcases ij with ⟨i, j⟩
    by_cases hij : i ≤ j
    · simp [g, h, hij]
    · have hji : j ≤ i := le_of_not_ge hij
      simp [g, h, hij, min_eq_right hji, max_eq_left hji]
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun ij : Fin n × Fin n =>
      label (g ij).1) (t := (Finset.univ.filter fun i => label i) ×ˢ (Finset.univ : Finset Bool))
      g (fun _ hx => by simpa using hx) hinj.injOn
  simpa [symmetricLabelCount, g, Nat.mul_comm] using hcard

/-- `hijnumber`: exponential count bound for the actual symmetric labels.
The independent-coordinate moment estimate also covers zero coordinate mass. -/
theorem symmetricLabelCount_tail_exp_power {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (jointWithGOE law n).real
        {xw | (n : ℝ) ^ (1 + α * p.ρ + ε) < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}
          ≤ Real.exp (-(n : ℝ) ^ (1 + α * p.ρ + ε) / 4) := by
  classical
  obtain ⟨_, C, _, hC, htail⟩ := scaledEntryLaw_tail_bounds hα law
  let b := (Real.exp 1 - 1) * C
  let a := 1 + α * p.ρ
  have hlim₁ : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim₁.eventually (eventually_ge_atTop (4 * b)))
  refine ⟨N₁, ?_⟩
  intro n hn hnpos
  let R := (n : ℝ) ^ (-p.ρ)
  let S : Set ℝ := {x | R ≤ |x|}
  let μ := scaledEntryLaw law n
  let t := (n : ℝ) ^ (a + ε)
  let U : Set (UpperEntries n) := {x | t / 2 < (countHits S x : ℝ)}
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hU : MeasurableSet U := measurableSet_lt measurable_const (measurable_countHits_real hS)
  have hcount (x : UpperEntries n) :
      symmetricLabelCount (observedLabel p x) ≤ 2 * countHits S x := by
    have h := symmetricLabelCount_le_two_upper (observedLabel p x)
    have hfilter : (Finset.univ.filter fun i => observedLabel p x i).card = countHits S x := by
      unfold countHits
      congr 1
    rwa [hfilter] at h
  have hUbar :
      {xw : UpperEntries n × UpperEntries n | t < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}
        ⊆ Prod.fst ⁻¹' U := by
    intro xw hx
    have hh : (symmetricLabelCount (observedLabel p xw.1) : ℝ) ≤ 2 * (countHits S xw.1 : ℝ) := by
      exact_mod_cast hcount xw.1
    have hx' : t < (symmetricLabelCount (observedLabel p xw.1) : ℝ) := hx
    change t / 2 < (countHits S xw.1 : ℝ)
    linarith
  have hMeasure :
      (jointWithGOE law n).real (Prod.fst ⁻¹' U) = (levySequence law n).real U := by
    simp only [Measure.real, jointWithGOE, ← Measure.map_apply measurable_fst hU,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hpow : (n : ℝ) * R ^ α = (n : ℝ) ^ (1 - α * p.ρ) := by
    dsimp only [R]
    rw [← Real.rpow_mul hn'.le]
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    congr 1
    ring
  have hprob : μ.real S ≤ C * (n : ℝ) ^ (α * p.ρ - 1) := by
    refine (htail n hnpos R hR.le).2.trans ?_
    calc
      C / ((n : ℝ) * R ^ α + 1) ≤ C / ((n : ℝ) * R ^ α) :=
        div_le_div_of_nonneg_left hC.le (mul_pos hn' (Real.rpow_pos_of_pos hR _)) (by linarith)
      _ = _ := by
        rw [hpow, div_eq_mul_inv, ← Real.rpow_neg hn'.le]
        congr 2
        ring
  have hdim_nat : Fintype.card (UpperIndex n) ≤ n ^ 2 := by
    have h := Fintype.card_le_of_injective
      (Subtype.val : UpperIndex n → Fin n × Fin n) Subtype.val_injective
    simpa [Fintype.card_prod, pow_two] using h
  have hdim : (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast hdim_nat
  have h_exp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (by simp)
  have hmoment :
      (Fintype.card (UpperIndex n) : ℝ) * ((Real.exp 1 - 1) * μ.real S)
        ≤ b * (n : ℝ) ^ a := by
    calc
      _ ≤ (n : ℝ) ^ (2 : ℕ) * ((Real.exp 1 - 1) * (C * (n : ℝ) ^ (α * p.ρ - 1))) :=
        mul_le_mul hdim (mul_le_mul_of_nonneg_left hprob h_exp)
          (mul_nonneg h_exp measureReal_nonneg) (sq_nonneg _)
      _ = _ := by
        dsimp only [b, a]
        rw [← Real.rpow_natCast (n : ℝ) 2]
        have heq : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (α * p.ρ - 1) =
            (n : ℝ) ^ (1 + α * p.ρ) := by
          rw [← Real.rpow_add hn']
          congr 1
          ring
        norm_num only [Nat.cast_ofNat]
        rw [mul_left_comm, mul_left_comm ((n : ℝ) ^ (2 : ℝ)), heq]
        ring
  have hA : b * (n : ℝ) ^ a ≤ t / 4 := by
    have h := mul_le_mul_of_nonneg_right (hN₁ n hn)
      (Real.rpow_nonneg hn'.le a)
    rw [← Real.rpow_add hn', add_comm ε a] at h
    dsimp only [t]
    linarith
  have hUpper' := measureReal_countHits_gt_le (ι := UpperIndex n) μ hS (t / 2)
  calc
    _ ≤ (jointWithGOE law n).real (Prod.fst ⁻¹' U) := measureReal_mono hUbar
    _ = (levySequence law n).real U := hMeasure
    _ ≤ Real.exp ((Fintype.card (UpperIndex n) : ℝ) * ((Real.exp 1 - 1) * μ.real S) - t / 2) := hUpper'
    _ ≤ Real.exp (-t / 4) := by
      apply Real.exp_le_exp.mpr
      linarith

/-- `hijnumber`: the stated exponential exceptional probability. -/
theorem symmetricLabelCount_tail_exp {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (jointWithGOE law n).real
        {xw | (n : ℝ) ^ (1 + α * p.ρ + ε) < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}
          ≤ Real.exp (-(n : ℝ) / 4) := by
  obtain ⟨N₀, h⟩ := symmetricLabelCount_tail_exp_power hα hε p law
  refine ⟨N₀, fun n hn hnpos => (h n hn hnpos).trans (Real.exp_le_exp.mpr ?_)⟩
  have hp : 1 ≤ 1 + α * p.ρ + ε := by linarith [mul_pos hα p.ρ_pos]
  have hpow := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hnpos) hp
  rw [Real.rpow_one] at hpow
  linarith

/-- `hijnumber`: consequence at any prescribed polynomial rate. -/
theorem symmetricLabelCount_tail {α ε D : ℝ} (hα : 0 < α) (hε : 0 < ε) (hD : 0 < D)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (jointWithGOE law n).real
        {xw | (n : ℝ) ^ (1 + α * p.ρ + ε) < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}
          ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨N₁, h⟩ := symmetricLabelCount_tail_exp_power hα hε p law
  have hpos : 0 < α * p.ρ + ε := add_pos (mul_pos hα p.ρ_pos) hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (α * p.ρ + ε)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop (4 * D)))
  refine ⟨max N₁ N₂, fun n hn hnpos => (h n ((le_max_left _ _).trans hn) hnpos).trans ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hlog : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn').trans (by linarith)
  have hDlog := mul_le_mul_of_nonneg_left hlog hD.le
  have hB := mul_le_mul_of_nonneg_left (hN₂ n ((le_max_right _ _).trans hn)) hn'.le
  have heq : (n : ℝ) * (n : ℝ) ^ (α * p.ρ + ε) = (n : ℝ) ^ (1 + α * p.ρ + ε) := by
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    congr 1
    ring
  rw [heq] at hB
  rw [Real.rpow_def_of_pos hn' (-D)]
  apply Real.exp_le_exp.mpr
  linarith

end LevyProbe
