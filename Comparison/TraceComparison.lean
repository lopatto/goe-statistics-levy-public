module

public import Reduction.Contracts
import Comparison.ExpectationBounds
import Comparison.InterpolationEvent
import Comparison.LabeledExpectation
import Comparison.ProductTest
import Comparison.ResolventHeight
import Comparison.TraceProducts
import EntryLaw.LabelCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The trace comparison from the conditional Green estimate

At height n^(-1-τ), the coarse entry bounds at height n^(δ-1) give
bounds of order n^(2δ+τ). The derivative bounds are averaged over the
label classes before taking limits, so small label probabilities never
need a uniform lower bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private def tooManyLabels {α : ℝ} {n : ℕ} (p : Cutoffs α) (W : ℝ) :
    Set (UpperEntries n × UpperEntries n) :=
  {xw | W < (symmetricLabelCount (observedLabel p xw.1) : ℝ)}

private theorem measurableSet_tooManyLabels {α : ℝ} {n : ℕ} (p : Cutoffs α) (W : ℝ) :
    MeasurableSet (tooManyLabels (n := n) p W) := by
  change MeasurableSet ((fun xw : UpperEntries n × UpperEntries n => observedLabel p xw.1) ⁻¹'
    {l | W < (symmetricLabelCount l : ℝ)})
  exact ((measurable_observedLabel p n).comp measurable_fst) ((Set.toFinite _).measurableSet)

private def interpProduct {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (i j : Fin m → Fin n) (u : Fin m → ℝ) (η γ : ℝ) (xw : UpperEntries n × UpperEntries n) : ℝ :=
  imaginaryEntryProduct (interpolate p law γ xw) i j u (fun _ => η)

private theorem abs_interpProduct_integral_le {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (μ : Measure (UpperEntries n × UpperEntries n))
    [IsProbabilityMeasure μ] (i j : Fin m → Fin n) (u : Fin m → ℝ) (η γ G : ℝ)
    (hglobal : ∀ (x : UpperEntries n) (k l : Fin n) (a : Fin m), ‖resolventEntry x k l (u a) η‖ ≤ G) :
    |∫ xw, interpProduct p law i j u η γ xw ∂μ| ≤ G ^ m := by
  rw [← Real.norm_eq_abs]
  simpa [interpProduct] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun xw =>
    norm_imaginaryEntryProduct_le (interpolate p law γ xw) i j u _ (fun a =>
      hglobal (interpolate p law γ xw) (i a) (j a) a))

private theorem averaged_interpProduct_comparison {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (u : Fin m → ℝ) {η : ℝ} (hη : 0 < η)
    {G W A B : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hglobal : ∀ (x : UpperEntries n) (k l : Fin n) (a : Fin m), ‖resolventEntry x k l (u a) η‖ ≤ G)
    {s : Set (UpperEntries n × UpperEntries n)} (hs : MeasurableSet s)
    (hcond : ∀ l : UpperIndex n → Bool, (symmetricLabelCount l : ℝ) ≤ W →
      0 < jointWithGOE law n (labelClass p l) → ∀ i j : Fin m → Fin n,
        |(∫ xw, interpProduct p law i j u η 1 xw ∂(conditionalLabelLaw p law l)) -
          (∫ xw, interpProduct p law i j u η 0 xw ∂(conditionalLabelLaw p law l))| ≤
          A + B * (conditionalLabelLaw p law l).real s) (i j : Fin m → Fin n) :
    |(∫ x, imaginaryEntryProduct x i j u (fun _ => η) ∂(levySequence law n)) -
      (∫ x, imaginaryEntryProduct x i j u (fun _ => η) ∂(perturbedLaw p law n))| ≤
        A + B * (jointWithGOE law n).real s + (2 * G ^ m) * (jointWithGOE law n).real (tooManyLabels p W) := by
  let μ := jointWithGOE law n
  let f := interpProduct p law i j u η 1
  let g := interpProduct p law i j u η 0
  have hf : Integrable f μ := integrable_comp_imaginaryEntryProduct μ (measurable_interpolate p law n 1) i j u hη
  have hg : Integrable g μ := integrable_comp_imaginaryEntryProduct μ (measurable_interpolate p law n 0) i j u hη
  have hm := measurable_imaginaryEntryProduct i j u (fun _ => η) (fun _ => hη)
  rw [← map_interpolate_one p law n, perturbedLaw,
    integral_map (measurable_interpolate p law n 1).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_interpolate p law n 0).aemeasurable hm.aestronglyMeasurable]
  change |(∫ xw, f xw ∂μ) - (∫ xw, g xw ∂μ)| ≤ _
  refine abs_integral_sub_le_of_conditionalLabels p law hf hg hs (measurableSet_tooManyLabels p W)
    A B (2 * G ^ m) (fun l hl => ?_)
  let ν := conditionalLabelLaw p law l
  let _ : IsProbabilityMeasure ν := conditionalLabelLaw_probability p law l hl
  have hC : 0 ≤ 2 * G ^ m := by positivity
  have hνs : 0 ≤ ν.real s := ENNReal.toReal_nonneg
  have hνt : 0 ≤ ν.real (tooManyLabels p W) := ENNReal.toReal_nonneg
  by_cases hc : (symmetricLabelCount l : ℝ) ≤ W
  · exact (hcond l hc hl i j).trans (le_add_of_nonneg_right (by positivity))
  · have hlarge : labelClass p l ⊆ tooManyLabels p W := by
      intro xw hx
      rw [labelClass_eq_fiber] at hx
      have hlabel : observedLabel p xw.1 = l := hx
      change W < (symmetricLabelCount (observedLabel p xw.1) : ℝ)
      rw [hlabel]
      exact lt_of_not_ge hc
    have hprob : 1 ≤ ν.real (tooManyLabels p W) :=
      (conditionalLabelLaw_real_labelClass p law l hl).ge.trans (measureReal_mono hlarge)
    have hf' := abs_interpProduct_integral_le p law ν i j u η 1 G hglobal
    have hg' := abs_interpProduct_integral_le p law ν i j u η 0 G hglobal
    calc
      _ ≤ |∫ xw, f xw ∂ν| + |∫ xw, g xw ∂ν| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (∫ xw, f xw ∂ν) 0 (∫ xw, g xw ∂ν)
      _ ≤ 2 * G ^ m := by linarith
      _ ≤ (2 * G ^ m) * ν.real (tooManyLabels p W) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprob hC
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem integral_abs_coordinateProductDerivative_le {m ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (x : Ω → Fin m → ℝ) (j : Fin ℓ → Fin m) {B G : ℝ} (hB : 1 ≤ B) (hG : 1 ≤ G)
    (hgood : ∀ sample ∉ s, ∀ a, |x sample a| ≤ B) (hglobal : ∀ sample a, |x sample a| ≤ G) :
    ∫ sample, |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j (x sample)| ∂μ ≤ B ^ m + G ^ m * μ.real s := by
  let f sample := |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j (x sample)|
  have hf : 0 ≤ ∫ sample, f sample ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hs' := norm_integral_le_good_bad (μ := μ) (f := f) hs (pow_nonneg (zero_le_one.trans hB) m)
    (A := G ^ m)
    (fun sample hsample => by simpa only [f, Real.norm_eq_abs, abs_abs] using
      abs_coordinateDerivative_product_le j (x sample) hB (hgood sample hsample))
    (fun sample => by simpa only [f, Real.norm_eq_abs, abs_abs] using
      abs_coordinateDerivative_product_le j (x sample) hG (hglobal sample))
  simpa only [f, Real.norm_of_nonneg hf, Measure.real] using hs'

private theorem abs_coordinateProductDerivative_le_rpow {m ℓ : ℕ} {N r : ℝ}
    (hN : 1 ≤ N) (hr : 0 ≤ r) (j : Fin ℓ → Fin m) (x : Fin m → ℝ)
    (hx : ∀ i, |x i| ≤ N ^ r) :
    |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x| ≤ N ^ (r * (m : ℝ)) := by
  rw [Real.rpow_mul_natCast (zero_le_one.trans hN) r m]
  exact abs_coordinateDerivative_product_le j x (Real.one_le_rpow hN hr) hx

private theorem rpow_mul_le_inverse {N q D : ℝ} (hN : 1 ≤ N) (hqD : q + 1 ≤ D) :
    N ^ q * N ^ (-D) ≤ N ^ (-1 : ℝ) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

private theorem coordinateProduct_small_box {m ℓ : ℕ} {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε)
    (hThr : 2 ≤ N ^ ε) (j : Fin ℓ → Fin m) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 2 * N ^ ε) :
    |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x| ≤ N ^ ((3 * (m : ℝ)) * ε) := by
  have hx' (a : Fin m) : |x a| ≤ N ^ (2 * ε) := by
    refine (hx a).trans ?_
    rw [show 2 * ε = ε * ((2 : ℕ) : ℝ) by norm_num [mul_comm],
      Real.rpow_mul_natCast (zero_le_one.trans hN), pow_two]
    exact mul_le_mul_of_nonneg_right hThr (by positivity)
  exact (abs_coordinateProductDerivative_le_rpow hN (by positivity) j x hx').trans
    (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith))

private theorem coordinateProduct_large_box {m ℓ : ℕ} {N : ℝ} (hN₂ : 2 ≤ N)
    (j : Fin ℓ → Fin m) (x : Fin m → ℝ) (hx : ∀ a, |x a| ≤ 2 * N ^ 2) :
    |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x| ≤ N ^ (3 * (m : ℝ)) := by
  have hN : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 2).trans hN₂
  refine abs_coordinateProductDerivative_le_rpow hN (by norm_num) j x fun a => (hx a).trans ?_
  have heq : N ^ (3 : ℝ) = N ^ (3 : ℕ) := Real.rpow_natCast N 3
  rw [heq, show N ^ (3 : ℕ) = N * N ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hN₂ (sq_nonneg _)

private theorem bound_rpow_comparison_errors {N r C A q b d D S L : ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hC : 0 < C) (hA : 0 < A) (hq : q ≤ r/2)
    (hbD : b+1 ≤ D) (hdD : d+1 ≤ D) (hS : S ≤ A * N ^ (-D)) (hL : L ≤ N ^ (-D)) :
    C * N ^ (-r) * (N ^ q + 1) + (C * N ^ (-r) * N ^ b + C * N ^ d) * S + (2 * N ^ b) * L ≤
      (C * (2 + 2 * A) + 2) * N ^ (-min (r/2) 1) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  let c := min (r/2) 1
  have hc₁ : c ≤ r/2 := min_le_left _ _
  have hc₂ : c ≤ 1 := min_le_right _ _
  have hgood : N ^ (-r) * N ^ q ≤ N ^ (-c) := by
    rw [← Real.rpow_add hN']
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hr₁ : N ^ (-r) ≤ 1 := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hr.le))
  have hr₂ : N ^ (-r) ≤ N ^ (-c) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hNinv : N ^ (-1 : ℝ) ≤ N ^ (-c) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hS' (u : ℝ) (hu : u + 1 ≤ D) : N ^ u * S ≤ A * N ^ (-c) := by
    calc
      _ ≤ N ^ u * (A * N ^ (-D)) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = A * (N ^ u * N ^ (-D)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((rpow_mul_le_inverse hN hu).trans hNinv) hA.le
  have hS'' : N ^ (-r) * (N ^ b * S) ≤ A * N ^ (-c) := by
    refine (mul_le_mul_of_nonneg_left (hS' b hbD) (by positivity)).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ (by positivity : 0 ≤ A * N ^ (-c))
  have hL' : N ^ b * L ≤ N ^ (-c) :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans ((rpow_mul_le_inverse hN hbD).trans hNinv)
  change _ ≤ (C * (2 + 2 * A) + 2) * N ^ (-c)
  calc
    _ = C * (N ^ (-r) * N ^ q) + C * N ^ (-r) + C * (N ^ (-r) * (N ^ b * S)) +
        C * (N ^ d * S) + 2 * (N ^ b * L) := by ring
    _ ≤ C * N ^ (-c) + C * N ^ (-c) + C * (A * N ^ (-c)) + C * (A * N ^ (-c)) +
        2 * N ^ (-c) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hgood hC.le) (mul_le_mul_of_nonneg_left hr₂ hC.le))
        (mul_le_mul_of_nonneg_left hS'' hC.le))
        (mul_le_mul_of_nonneg_left (hS' d hdD) hC.le))
        (mul_le_mul_of_nonneg_left hL' (by norm_num))
    _ = _ := by ring

/-- `gtestimate`: the manuscript's quantitative trace-product estimate follows
from its conditional Green comparison and its coarse interpolation bounds. -/
theorem traceComparison_at_fine_height_of_greenComparison (green : GreenComparison)
    (α : ℝ) (p : Cutoffs α) (law : EntryLaw α) (lo hi : ℝ) (hα : 0 < α) (hα₂ : α < 2)
    (near : ∀ σ : ℝ, 0 < σ → σ < 1 → NearInterpolation p law (Icc lo hi) σ)
    (m : ℕ) (hm : 0 < m) :
    ∃ τ₀ > 0, τ₀ ≤ 1/4 ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ δ ∈ Ioo 0 (τ/(4*(m:ℝ))),
      TraceComparison (levySequence law) (perturbedLaw p law) (Icc lo hi) m τ := by
  classical
  obtain ⟨ε, rate, hε, hr, hgreen⟩ := green α p law m hα hα₂ hm
  let C₀ := 3 * (m : ℝ)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨d₀, hd₀⟩ := hgreen C₀ hC₀
  let d := d₀ + 1
  obtain ⟨C, hC, n₀, hconditional⟩ := hd₀ d (Nat.lt_succ_self d₀)
  let τ₀ := min (1/4) (min (ε/4) (rate/(4*(m:ℝ))))
  have hτ₀ : 0 < τ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ₀q : τ₀ ≤ 1/4 := min_le_left _ _
  refine ⟨τ₀,hτ₀,hτ₀q,?_⟩
  intro τ hτ δ hδ
  have hm₁ : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm
  have hτq : τ < 1/4 := hτ.2.trans_le hτ₀q
  have hτε : τ < ε/4 := hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτr : τ < rate/(4*(m:ℝ)) := hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδτ : δ < τ/4 := hδ.2.trans_le (div_le_div_of_nonneg_left hτ.1.le (by norm_num)
    (by nlinarith only [hm₁]))
  have hδ₁ : δ < 1 := by linarith only [hδτ,hτq]
  have hGoodε : 2*δ+τ ≤ ε := by linarith only [hδτ,hτε,hε]
  have hGoodRate : (2*δ+τ)*(m:ℝ) ≤ rate/2 := by
    have hτm := (lt_div_iff₀ (by positivity : 0 < 4*(m:ℝ))).mp hτr
    have hδm := mul_lt_mul_of_pos_right hδτ hm'
    nlinarith only [hτm,hδm,hr]
  let D := max (2 * (m : ℝ)) (C + C₀) + 1
  have hD : 0 < D := by
    have : 2 * (m : ℝ) ≤ max (2 * (m : ℝ)) (C + C₀) := le_max_left _ _
    dsimp [D]
    linarith
  obtain ⟨A, hA, n₁, hnear⟩ := near δ hδ.1 hδ₁ δ D hδ.1 hD
  obtain ⟨n₂, hlabel⟩ := symmetricLabelCount_tail hα hε hD p law
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ n₀ ≤ n ∧ n₁ ≤ n ∧ n₂ ≤ n ∧ 2 ≤ (n : ℝ)^ε := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop n₀, eventually_ge_atTop n₁,
      eventually_ge_atTop n₂, hlim.eventually (eventually_ge_atTop (2 : ℝ))]
      with n hn hn₀ hn₁ hn₂ he
    exact ⟨hn, hn₀, hn₁, hn₂, he⟩
  obtain ⟨nStart, hstart⟩ := eventually_atTop.1 hEv
  refine ⟨min (rate/2) 1, C * (2 + 2 * A) + 2, by positivity,
    by positivity, nStart, ?_⟩
  intro n hn hnpos u hu
  obtain ⟨hn₂', hn₀, hn₁, hn₂, hεbox⟩ := hstart n hn
  let N := (n : ℝ)
  have hN₂ : 2 ≤ N := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn₂'
  have hN₀ : 1 < N := (by norm_num : (1:ℝ) < 2).trans_le hN₂
  have hN₁ := hN₀.le
  have hN : 0 < N := zero_lt_one.trans hN₀
  let η := N ^ (-1-τ)
  let η₀ := N ^ (δ-1)
  let G := N ^ (2 : ℕ)
  let Bgood := N ^ (2*δ+τ)
  let W := N ^ (1 + α * p.ρ + ε)
  let bad := comparisonBad (n := n) p law u (fun _ => η₀) (N ^ δ)
  let badFine := comparisonBad (n := n) p law u (fun _ => η) (N ^ ε)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hηle : η ≤ η₀ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hτ.1,hδ.1,hτq])
  have hηmin : N ^ (-2 : ℝ) < η := Real.rpow_lt_rpow_of_exponent_lt hN₀ (by linarith only [hτq])
  have hηinv : η⁻¹ = N ^ (1+τ) := by
    dsimp [η]
    rw [show -1-τ = -(1+τ) by ring, Real.rpow_neg hN.le, inv_inv]
  have hRatio : (η₀ / η) * N ^ δ = Bgood := by
    rw [div_eq_mul_inv, hηinv]
    dsimp [η₀, Bgood]
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    ring
  have hG₁ : 1 ≤ G := one_le_pow₀ hN₁
  have hBg₁ : 1 ≤ Bgood := Real.one_le_rpow hN₁ (by linarith only [hτ.1,hδ.1])
  have hGpow : G ^ m = N ^ (2 * (m : ℝ)) := by
    rw [Real.rpow_mul_natCast hN.le, Real.rpow_two]
  have hBgpow : Bgood ^ m = N ^ ((2*δ+τ) * (m : ℝ)) := (Real.rpow_mul_natCast hN.le _ _).symm
  have hglobal (x : UpperEntries n) (i j : Fin n) (a : Fin m) :
      ‖resolventEntry x i j (u a) η‖ ≤ G := by
    refine (norm_resolventEntry_le_inv_height x i j (u a) hη).trans ?_
    rw [hηinv, show G = N ^ (2 : ℝ) from (Real.rpow_two N).symm]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hτ.1,hδ.1,hτq])
  have hbad : MeasurableSet bad := measurableSet_comparisonBad p law u _ (fun _ => hη₀) _
  have hsub : badFine ⊆ bad := comparisonBad_subset_of_height_ratio p law u _ _ (fun _ => hη)
    (fun _ => hηle) (fun _ => hRatio.le.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hGoodε))
  let μ := jointWithGOE law n
  have hbadProb : μ.real bad ≤ A * N ^ (-D) := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (hnear n hn₁ hnpos)
    rintro xw ⟨a, i, j, γ, hγ, hnorm⟩
    exact ⟨u a, η₀, i, j, γ, hu a, hη₀, le_rfl, hγ, hnorm⟩
  have hlabelProb : μ.real (tooManyLabels p W) ≤ N ^ (-D) := hlabel n hn₂ hnpos
  let F := fun x : Fin m → ℝ => ∏ i, x i
  let A' := C * N ^ (-rate) * (Bgood ^ m + 1)
  let B' := C * N ^ (-rate) * G ^ m + C * N ^ (C+C₀)
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  change |(∫ x, ∏ a, (traceResolvent x (u a) η).im ∂(levySequence law n)) -
    (∫ x, ∏ a, (traceResolvent x (u a) η).im ∂(perturbedLaw p law n))| ≤ _
  refine (abs_integral_traceProduct_sub_le hnpos _ _ u hη (B := A' + B' * μ.real bad +
    (2 * G ^ m) * μ.real (tooManyLabels p W)) (fun js => ?_)).trans ?_
  · refine averaged_interpProduct_comparison p law u hη (zero_le_one.trans hG₁) hA' hB' hglobal hbad
      (fun label hcount hpos i j => ?_) js js
    let ν := conditionalLabelLaw p law label
    let _ : IsProbabilityMeasure ν := conditionalLabelLaw_probability p law label hpos
    let J := Bgood ^ m + G ^ m * ν.real bad
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    let coord (i' j' : Fin m → Fin n) (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (a : Fin m) :=
      (resolventEntry (interpolate p law γ xw) (i' a) (j' a) (u a) η).im
    have hderivative (ℓ : ℕ) (indices : Fin ℓ → Fin m) (i' j' : Fin m → Fin n)
        (γ : ℝ) (hγ : γ ∈ Icc (0:ℝ) 1) :
        (∫ xw, |coordinateDerivative F indices (coord i' j' γ xw)| ∂ν) ≤ J := by
      refine integral_abs_coordinateProductDerivative_le hbad (coord i' j' γ) indices hBg₁ hG₁ ?_ ?_
      · intro xw hx a
        refine (Complex.abs_im_le_norm _).trans ?_
        have hcoarse (k l : Fin n) := norm_interpolated_resolventEntry_le_of_notMem_comparisonBad
          hx a k l hγ
        exact (norm_resolventEntry_le_height_ratio (interpolate p law γ xw) (u a) hη hηle hcoarse
          (i' a) (j' a)).trans_eq hRatio
      · exact fun xw a => (Complex.abs_im_le_norm _).trans
          (hglobal (interpolate p law γ xw) (i' a) (j' a) a)
    have hCdiff : ContDiff ℝ d F := (contDiff_coordinateProduct m).of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl d).le
    have hc := hconditional n hn₀ hnpos u (fun _ => η) F (fun _ => true) label
      (fun _ => hηmin) hCdiff
      (fun _ _ indices x hx => coordinateProduct_small_box hN₁ hε hεbox indices x hx)
      (fun _ _ indices x hx => coordinateProduct_large_box hN₂ indices x hx)
      hcount hpos J hJ (fun ℓ _ indices i' j' γ hγ => by simpa [coord] using hderivative ℓ indices i' j' γ hγ)
      i j 1 (by simp)
    change |(∫ xw, interpProduct p law i j u η 1 xw ∂ν) -
      (∫ xw, interpProduct p law i j u η 0 xw ∂ν)| <
        C * N ^ (-rate) * (J+1) + C * ν.real badFine * N ^ (C+C₀) at hc
    refine hc.le.trans ?_
    have hQ : ν.real badFine ≤ ν.real bad := measureReal_mono hsub
    calc
      _ ≤ C * N ^ (-rate) * (J+1) + C * ν.real bad * N ^ (C+C₀) := by gcongr
      _ = A' + B' * ν.real bad := by dsimp [A', B', J]; ring
  · dsimp [A', B']
    rw [hGpow, hBgpow]
    refine bound_rpow_comparison_errors hN₁ hr hC hA hGoodRate ?_ ?_ hbadProb hlabelProb
    · dsimp [D]; gcongr; exact le_max_left _ _
    · dsimp [D]; gcongr; exact le_max_right _ _

/-- Trace comparison at a single selected fine height. -/
theorem traceComparison_of_greenComparison (green : GreenComparison)
    (α : ℝ) (p : Cutoffs α) (law : EntryLaw α) (lo hi : ℝ) (hα : 0 < α) (hα₂ : α < 2)
    (near : ∀ σ : ℝ, 0 < σ → σ < 1 → NearInterpolation p law (Icc lo hi) σ)
    (m : ℕ) (hm : 0 < m) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      TraceComparison (levySequence law) (perturbedLaw p law) (Icc lo hi) m τ := by
  obtain ⟨τ₀,hτ₀,hτ₀q,h⟩ := traceComparison_at_fine_height_of_greenComparison
    green α p law lo hi hα hα₂ near m hm
  let τ := τ₀/2
  have hτ : τ ∈ Ioo 0 τ₀ := ⟨half_pos hτ₀,half_lt_self hτ₀⟩
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let L := τ/(4*(m:ℝ))
  have hL : 0 < L := div_pos hτ.1 (by positivity)
  exact ⟨τ,hτ.1,hτ.2.trans_le (hτ₀q.trans (by norm_num)),h τ hτ (L/2) ⟨half_pos hL,half_lt_self hL⟩⟩

end LevyProbe
