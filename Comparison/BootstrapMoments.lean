module

public import Comparison.InterpolationEvent
public import Comparison.PowerTest
import Comparison.LabeledExpectation
import Comparison.ResolventHeight
import EntryLaw.LabelCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High-moment control along the interpolation

For positive-mass label classes, take the supremum of the conditional moments
and absorb their derivative contribution. The constant and conditional bad
probability terms then average exactly across all labels.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- `gvcompare`: choose one of the two real coordinates of a complex number. -/
def comparisonProjection (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem abs_comparisonProjection_le (b : Bool) (z : ℂ) : |comparisonProjection b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem norm_le_abs_comparisonProjections (z : ℂ) :
    ‖z‖ ≤ |comparisonProjection true z| + |comparisonProjection false z| := by
  simpa [comparisonProjection] using (Complex.norm_le_abs_re_add_abs_im z).trans_eq (add_comm _ _)

/-- `fpexpectation1`: the high-moment integrand at fixed indices, parameter and height. -/
def resolventPowerValue {n : ℕ} (k : ℕ) (proj : Bool) (x : UpperEntries n)
    (i j : Fin n) (E η : ℝ) : ℝ :=
  powerComparisonTest k (comparisonProjection proj (resolventEntry x i j E η))

theorem resolventPowerValue_nonneg {n : ℕ} (k : ℕ) (proj : Bool)
    (x : UpperEntries n) (i j : Fin n) (E η : ℝ) : 0 ≤ resolventPowerValue k proj x i j E η :=
  zero_le_one.trans (one_le_powerComparisonTest k _)

theorem resolventPowerValue_le {n : ℕ} (k : ℕ) (proj : Bool) (x : UpperEntries n)
    (i j : Fin n) (E η : ℝ) {B : ℝ} (hB : ‖resolventEntry x i j E η‖ ≤ B) :
    resolventPowerValue k proj x i j E η ≤ B ^ (2*k) + 1 :=
  powerComparisonTest_le_of_abs_le k ((abs_comparisonProjection_le proj _).trans hB)

theorem measurable_resolventPowerValue {n : ℕ} (k : ℕ) (proj : Bool)
    (i j : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable (fun x : UpperEntries n => resolventPowerValue k proj x i j E η) := by
  have hR := (continuous_resolventEntry i j E η hη.ne').measurable
  have hP : Measurable (comparisonProjection proj) := by
    cases proj
    · exact Complex.continuous_re.measurable
    · exact Complex.continuous_im.measurable
  have h := hP.comp hR
  exact (h.pow_const (2*k)).add_const 1

theorem integrable_comp_resolventPowerValue {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {M : Ω → UpperEntries n} (hM : Measurable M)
    (k : ℕ) (proj : Bool) (i j : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => resolventPowerValue k proj (M x) i j E η) μ := by
  refine (integrable_const (η⁻¹ ^ (2*k) + 1)).mono'
    ((measurable_resolventPowerValue k proj i j E hη).comp hM).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (resolventPowerValue_nonneg k proj (M x) i j E η)]
  exact resolventPowerValue_le k proj (M x) i j E η (norm_resolventEntry_le_inv_height _ i j E hη)

private theorem absorb_sup_bound {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hf : BddAbove (Set.range f)) (hf₀ : ∀ i, 0 ≤ f i) {A r : ℝ} (hr : r ≤ 1/2)
    (h : ∀ i, f i ≤ A + r * sSup (Set.range f)) (i : ι) : f i ≤ 2*A := by
  have hs := csSup_le (Set.range_nonempty f) (by rintro _ ⟨i, rfl⟩; exact h i)
  have hi := le_csSup hf (Set.mem_range_self i)
  have hsup : 0 ≤ sSup (Set.range f) := (hf₀ i).trans hi
  linarith [mul_le_mul_of_nonneg_right hr hsup]

private def interpPowerValue {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α) (k : ℕ)
    (proj : Bool) (i j : Fin n) (E η γ : ℝ) (xw : UpperEntries n × UpperEntries n) : ℝ :=
  resolventPowerValue k proj (interpolate p law γ xw) i j E η

private theorem integrable_interpPowerValue {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (μ : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure μ]
    (k : ℕ) (proj : Bool) (i j : Fin n) (E γ : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (interpPowerValue p law k proj i j E η γ) μ :=
  integrable_comp_resolventPowerValue μ (measurable_interpolate p law n γ) k proj i j E hη

private theorem integral_interpPowerValue_le {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (μ : Measure (UpperEntries n × UpperEntries n)) [IsProbabilityMeasure μ]
    (k : ℕ) (proj : Bool) (i j : Fin n) (E η γ : ℝ) {B : ℝ}
    (h : ∀ x, ‖resolventEntry x i j E η‖ ≤ B) :
    (∫ xw, interpPowerValue p law k proj i j E η γ xw ∂μ) ≤ B ^ (2*k) + 1 := by
  have hbound (xw : UpperEntries n × UpperEntries n) : ‖interpPowerValue p law k proj i j E η γ xw‖ ≤ B ^ (2*k) + 1 := by
    unfold interpPowerValue
    rw [Real.norm_of_nonneg (resolventPowerValue_nonneg _ _ _ _ _ _ _)]
    exact resolventPowerValue_le k proj _ i j E η (h _)
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hbound))

private theorem integral_abs_powerComparisonTest_derivative_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k ℓ : ℕ} (indices : Fin ℓ → Fin 1) (x : Ω → Fin 1 → ℝ)
    (hx : Integrable (fun y => powerComparisonTest k (x y 0)) μ) :
    (∫ y, |coordinateDerivative (fun z => powerComparisonTest k (z 0)) indices (x y)| ∂μ) ≤
      ((2*k).factorial : ℝ) * ∫ y, powerComparisonTest k (x y 0) ∂μ := by
  let A := ((2*k).factorial : ℝ)
  calc
    _ ≤ ∫ y, A * powerComparisonTest k (x y 0) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hx.const_mul A)
        (ae_of_all _ fun y => abs_coordinateDerivative_powerComparisonTest_le k indices (x y))
    _ = _ := integral_const_mul _ _

private theorem conditionalMoment_absorb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {μ : Measure Ω} (v : Fin n → Fin n → ℝ → Ω → ℝ)
    (h₀ : ∀ i j γ, 0 ≤ ∫ x, v i j γ x ∂μ)
    {M : ℝ} (hM : ∀ i j γ, (∫ x, v i j γ x ∂μ) ≤ M)
    {a A b : ℝ} (hMult : a * A ≤ 1/2)
    (hStep : ∀ J ≥ 0, (∀ i j γ, γ ∈ Icc (0 : ℝ) 1 → (∫ x, v i j γ x ∂μ) ≤ J) →
      ∀ i j γ, γ ∈ Icc (0 : ℝ) 1 →
        (∫ x, v i j γ x ∂μ) ≤ (∫ x, v i j 0 x ∂μ) + a * (A * J + 1) + b)
    (i j : Fin n) (γ : ℝ) (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (∫ x, v i j γ x ∂μ) ≤ 2 * ((∑ a : Fin n, ∑ b : Fin n, ∫ x, v a b 0 x ∂μ) + a + b) := by
  let T := Fin n × Fin n × ↥(Icc (0 : ℝ) 1)
  let Z (I : T) := ∫ x, v I.1 I.2.1 I.2.2.val x ∂μ
  let S := sSup (Set.range Z)
  let _ : Nonempty T := ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, by simp⟩)⟩
  have hbd : BddAbove (Set.range Z) := ⟨M, by rintro _ ⟨I, rfl⟩; exact hM I.1 I.2.1 _⟩
  have hS (i j : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ x, v i j t x ∂μ) ≤ S :=
    le_csSup hbd (Set.mem_range_self (f := Z) (i, j, (⟨t, ht⟩ : ↥(Icc (0 : ℝ) 1))))
  have hS₀ : 0 ≤ S := (h₀ i j γ).trans (hS i j γ hγ)
  refine absorb_sup_bound Z hbd (fun I => h₀ I.1 I.2.1 _) hMult ?_ (i, j, ⟨γ, hγ⟩)
  rintro ⟨i', j', ⟨t, ht⟩⟩
  have ht' := hStep S hS₀ hS i' j' t ht
  have hbase : (∫ x, v i' j' 0 x ∂μ) ≤ ∑ a : Fin n, ∑ b : Fin n, ∫ x, v a b 0 x ∂μ :=
    (Finset.single_le_sum (fun c _ => h₀ i' c 0) (Finset.mem_univ j')).trans
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun d _ => h₀ c d 0) (Finset.mem_univ i'))
  exact ht'.trans (by linarith)

/-- `fpexpectation3`: for some comparison exponent, the unconditional moment
at any parameter is controlled by initial moments and the fixed-point bad-event probability. -/
theorem interpolation_powerMoment_comparison (green : GreenComparison)
    (α : ℝ) (p : Cutoffs α) (law : EntryLaw α) (hα : 0 < α) (hα₂ : α < 2) :
    ∃ ε > 0, ∀ k : ℕ, 0 < k → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ (E η : ℝ), (n : ℝ)⁻¹ ≤ η → ∀ (proj : Bool) (i j : Fin n) (γ : ℝ), γ ∈ Icc (0 : ℝ) 1 →
        (∫ xw, resolventPowerValue k proj (interpolate p law γ xw) i j E η ∂(jointWithGOE law n)) ≤
          2 * (∑ a : Fin n, ∑ b : Fin n,
            ∫ xw, resolventPowerValue k proj (interpolate p law 0 xw) a b E η ∂(jointWithGOE law n)) +
          C * (1 + (n : ℝ)^C * (jointWithGOE law n).real (pointwiseInterpolationBad p law E η ε)) := by
  classical
  obtain ⟨ε, rate, hε, hrate, hgreen⟩ := green α p law 1 hα hα₂ Nat.one_pos
  refine ⟨ε, hε, fun k hk => ?_⟩
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let F := fun x : Fin 1 → ℝ => powerComparisonTest k (x 0)
  let C₀ := 5 * (k : ℝ)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨d₀, hd₀⟩ := hgreen C₀ hC₀
  let d := d₀ + 1
  obtain ⟨C, hC, n₁, hconditional⟩ := hd₀ d (Nat.lt_succ_self d₀)
  let A := ((2*k).factorial : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hAbsorbLim : Tendsto (fun n : ℕ => C * (n : ℝ)^(-rate) * A) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hrate).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (tendsto_const_nhds.mul h).mul_const A
  have hAbsorb : ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^(-rate) * A ≤ 1/2 :=
    (hAbsorbLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono fun _ hn => hn.le
  have hGap₁ : ((2*k : ℕ) : ℝ) * ε < C₀ * ε := by
    push_cast
    dsimp [C₀]
    nlinarith [mul_pos hk' hε]
  have hGap₂ : ((2*k : ℕ) : ℝ) * (2 : ℝ) < C₀ := by
    push_cast
    dsimp [C₀]
    linarith
  have he₁ := eventually_powerComparisonTest_derivative_box k hε.le hGap₁
  have he₂ := eventually_powerComparisonTest_derivative_box k (by norm_num : (0:ℝ) ≤ 2) hGap₂
  obtain ⟨n₂, hLarge⟩ := symmetricLabelCount_tail hα hε (show 0 < 2*(k : ℝ) by positivity) p law
  have hEv : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ n₁ ≤ n ∧ n₂ ≤ n ∧
      C * (n : ℝ)^(-rate) * A ≤ 1/2 ∧
      (∀ ℓ (j : Fin ℓ → Fin 1) (x : Fin 1 → ℝ),
        (∀ a, |x a| ≤ 2 * (n : ℝ)^ε) → |coordinateDerivative F j x| ≤ (n : ℝ)^(C₀*ε)) ∧
      (∀ ℓ (j : Fin ℓ → Fin 1) (x : Fin 1 → ℝ),
        (∀ a, |x a| ≤ 2 * (n : ℝ)^(2:ℕ)) → |coordinateDerivative F j x| ≤ (n : ℝ)^C₀) := by
    filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop n₁, eventually_ge_atTop n₂, hAbsorb, he₁, he₂]
      with n hn hn₁ hn₂ hs hb₁ hb₂
    exact ⟨hn, hn₁, hn₂, hs, hb₁, fun ℓ j x hx => hb₂ ℓ j x (fun a => by simpa [Real.rpow_two] using hx a)⟩
  obtain ⟨n₀, hstart⟩ := eventually_atTop.1 hEv
  let C' := max (C+C₀) (2*C+2)
  have hC' : 0 < C' := (show 0 < 2*C+2 by positivity).trans_le (le_max_right _ _)
  refine ⟨C', hC', n₀, fun n hn hnpos E η hη₀ proj i j γ hγ => ?_⟩
  obtain ⟨hn₂', hn₁, hn₂, hsmall, hbox₁, hbox₂⟩ := hstart n hn
  let N := (n : ℝ)
  have hN' : 2 ≤ N := by change (2 : ℝ) ≤ (n : ℝ); exact_mod_cast hn₂'
  have hN₁ : 1 < N := (by norm_num : (1 : ℝ) < 2).trans_le hN'
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hη : 0 < η := (inv_pos.mpr hN).trans_le hη₀
  have hηmin : N^(-2:ℝ) < η := by
    refine (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hN₁ (show (-2:ℝ) < -1 by norm_num)) ?_)
    simpa [Real.rpow_neg hN.le, Real.rpow_one] using hη₀
  have hηinv : η⁻¹ ≤ N := by
    rw [← inv_inv N]
    exact (inv_le_inv₀ hη (inv_pos.mpr hN)).2 hη₀
  have hglobal (x : UpperEntries n) (a b : Fin n) : ‖resolventEntry x a b E η‖ ≤ N :=
    (norm_resolventEntry_le_inv_height x a b E hη).trans hηinv
  let M := N^(2*k) + 1
  let Q := pointwiseInterpolationBad (n := n) p law E η ε
  let L := {xw : UpperEntries n × UpperEntries n |
    N^(1+α*p.ρ+ε) < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}
  let μ := jointWithGOE law n
  have hQ : MeasurableSet Q := by
    unfold Q pointwiseInterpolationBad
    exact measurableSet_comparisonBad p law _ _ (fun _ => hη) _
  have hL : MeasurableSet L := by
    change MeasurableSet ((fun xw : UpperEntries n × UpperEntries n => observedLabel p xw.1) ⁻¹'
      {l | N^(1+α*p.ρ+ε) < (symmetricLabelCount l : ℝ)})
    exact ((measurable_observedLabel p n).comp measurable_fst) ((Set.toFinite _).measurableSet)
  let v (a b : Fin n) (t : ℝ) := interpPowerValue p law k proj a b E η t
  let g (xw : UpperEntries n × UpperEntries n) := 2 * ∑ a : Fin n, ∑ b : Fin n, v a b 0 xw
  have hv (ν : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure ν] (a b : Fin n) (t : ℝ) :
      Integrable (v a b t) ν := integrable_interpPowerValue p law ν k proj a b E t hη
  have hg (ν : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure ν] : Integrable g ν :=
    (integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hv ν a b 0))).const_mul 2
  have hg_eq (ν : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure ν] :
      (∫ xw, g xw ∂ν) = 2 * ∑ a : Fin n, ∑ b : Fin n, ∫ xw, v a b 0 xw ∂ν := by
    unfold g
    rw [integral_const_mul, integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hv ν a b 0))]
    simp_rw [integral_finsetSum _ (fun b _ => hv ν _ b 0)]
  have hv₀ (xw : UpperEntries n × UpperEntries n) (a b : Fin n) (t : ℝ) : 0 ≤ v a b t xw :=
    resolventPowerValue_nonneg k proj (interpolate p law t xw) a b E η
  let A₁ := 2*C*N^(-rate)
  let B₁ := 2*C*N^(C+C₀)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hAvg := integral_sub_le_of_conditionalLabels p law (hv μ i j γ) (hg μ) hQ hL A₁ B₁ M
    (fun label hpos => ?_)
  · have hμL : μ.real L ≤ N^(-(2*(k : ℝ))) := hLarge n hn₂ hnpos
    have hMassL : M * μ.real L ≤ 2 := by
      have hmval : M ≤ 2 * N^(2*k) := by
        dsimp [M]
        linarith [one_le_pow₀ hN₁.le (n := 2*k)]
      have heq : N^(2*k) = N^(2*(k:ℝ)) := by rw [← Real.rpow_natCast, Nat.cast_mul]; norm_num
      calc
        _ ≤ (2 * N^(2*k)) * N^(-(2*(k : ℝ))) := mul_le_mul hmval hμL measureReal_nonneg (by positivity)
        _ = 2 := by rw [heq, mul_assoc, ← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, mul_one]
    have hr₁ : N^(-rate) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁.le (neg_nonpos.mpr hrate.le)
    have hC₁ : 2*C+2 ≤ C' := le_max_right _ _
    have hC₂ : C+C₀ ≤ C' := le_max_left _ _
    have hB' : B₁ ≤ C' * N^C' := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hN₁.le hC₂)
      (by positivity) hC'.le
    have hQ₀ : 0 ≤ μ.real Q := measureReal_nonneg
    have hA' : A₁ ≤ 2*C := by
      dsimp [A₁]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ (by positivity : 0 ≤ 2*C)
    have hBound : A₁ + B₁ * μ.real Q + M * μ.real L ≤ C' * (1+N^C'*μ.real Q) := by
      have hQ' := mul_le_mul_of_nonneg_right hB' hQ₀
      rw [mul_add, mul_one, ← mul_assoc]
      linarith
    change (∫ xw, v i j γ xw ∂μ) ≤ 2 * (∑ a : Fin n, ∑ b : Fin n, ∫ xw, v a b 0 xw ∂μ) + _
    rw [← hg_eq μ]
    linarith [hAvg.trans hBound]
  · let ν := conditionalLabelLaw p law label
    let _ : IsProbabilityMeasure ν := conditionalLabelLaw_probability p law label hpos
    have hcap (a b : Fin n) (t : ℝ) : (∫ xw, v a b t xw ∂ν) ≤ M :=
      integral_interpPowerValue_le p law ν k proj a b E η t (fun x => hglobal x a b)
    by_cases hcount : (symmetricLabelCount label : ℝ) ≤ N^(1+α*p.ρ+ε)
    · have hStep (J : ℝ) (hJ : 0 ≤ J)
          (hJbound : ∀ a b t, t ∈ Icc (0 : ℝ) 1 → (∫ xw, v a b t xw ∂ν) ≤ J)
          (a b : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          (∫ xw, v a b t xw ∂ν) ≤ (∫ xw, v a b 0 xw ∂ν) +
            (C*N^(-rate))*(A*J+1) + C*ν.real Q*N^(C+C₀) := by
        let coord (a b : Fin 1 → Fin n) (t : ℝ) (xw : UpperEntries n × UpperEntries n) (l : Fin 1) :=
          comparisonProjection proj (resolventEntry (interpolate p law t xw) (a l) (b l) E η)
        have hderivative (ℓ : ℕ) (indices : Fin ℓ → Fin 1) (a b : Fin 1 → Fin n) (t : ℝ)
            (ht : t ∈ Icc (0:ℝ) 1) :
            (∫ xw, |coordinateDerivative F indices (coord a b t xw)| ∂ν) ≤ A*J := by
          have hInt : Integrable (fun xw => powerComparisonTest k (coord a b t xw 0)) ν :=
            hv ν (a 0) (b 0) t
          exact (integral_abs_powerComparisonTest_derivative_le indices (coord a b t) hInt).trans
            (mul_le_mul_of_nonneg_left (hJbound (a 0) (b 0) t ht) hA)
        have hF : ContDiff ℝ d F := (contDiff_powerComparisonTest k).of_le
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl d).le
        have hc := hconditional n hn₁ hnpos (fun _ => E) (fun _ => η) F (fun _ => proj) label
          (fun _ => hηmin) hF (fun ℓ _ j x => hbox₁ ℓ j x) (fun ℓ _ j x => hbox₂ ℓ j x)
          hcount hpos (A*J) (mul_nonneg hA hJ) (fun ℓ _ indices a' b' t' ht' =>
            hderivative ℓ indices a' b' t' ht') (fun _ => a) (fun _ => b) t ht
        change |(∫ xw, v a b t xw ∂ν) - (∫ xw, v a b 0 xw ∂ν)| <
          C*N^(-rate)*(A*J+1)+C*ν.real Q*N^(C+C₀) at hc
        have hb := (le_abs_self _).trans hc.le
        linarith
      have hAbs := conditionalMoment_absorb hnpos v
        (fun a b t => integral_nonneg fun xw => hv₀ xw a b t) hcap hsmall hStep i j γ hγ
      have hMass : 0 ≤ M * ν.real L := mul_nonneg hM measureReal_nonneg
      change (∫ xw, v i j γ xw ∂ν) - (∫ xw, g xw ∂ν) ≤ A₁+B₁*ν.real Q+M*ν.real L
      rw [hg_eq ν]
      dsimp [A₁,B₁]
      linarith
    · have hAdj : labelClass p label ⊆ L := by
        intro xw hx
        rw [labelClass_eq_fiber] at hx
        have hl : observedLabel p xw.1 = label := hx
        show N^(1+α*p.ρ+ε) < (symmetricLabelCount (observedLabel p xw.1) : ℝ)
        rw [hl]
        exact lt_of_not_ge hcount
      have hνL : 1 ≤ ν.real L :=
        (conditionalLabelLaw_real_labelClass p law label hpos).ge.trans (measureReal_mono hAdj)
      have hg₀ : 0 ≤ ∫ xw, g xw ∂ν := integral_nonneg fun xw => mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hv₀ xw a b 0)
      have hνQ : 0 ≤ ν.real Q := measureReal_nonneg
      have hmax := mul_le_mul_of_nonneg_left hνL hM
      change (∫ xw, v i j γ xw ∂ν) - (∫ xw, g xw ∂ν) ≤ A₁+B₁*ν.real Q+M*ν.real L
      linarith [hcap i j γ, mul_nonneg hB₁ hνQ]

end LevyProbe
