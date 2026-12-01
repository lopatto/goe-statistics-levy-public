module

public import Comparison.SiteMoments
public import Comparison.SiteComparisonRates
import EntryLaw.RemovalLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential Gaussian cutoff estimates at the manuscript threshold. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace LevyProbe

/-- The absolute tail at an arbitrary level in the original Gaussian scale. -/
theorem gaussianReal_abs_tail_le_variance {v : NNReal} (hv : 0 < (v:ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 v).real {x : ℝ | u < |x|} ≤ 2*Real.exp (-u^2/(2*(v:ℝ))) := by
  let ℓ := u/Real.sqrt (v:ℝ)
  have hs : 0 < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hv
  have hℓ : 0 ≤ ℓ := div_nonneg hu hs.le
  have hCut : ℓ*Real.sqrt (v:ℝ) = u := div_mul_cancel₀ _ hs.ne'
  have hArg : -ℓ^2/2 = -u^2/(2*(v:ℝ)) := by
    dsimp only [ℓ]
    rw [div_pow, Real.sq_sqrt hv.le]
    ring
  have h := gaussianReal_abs_tail_le v hℓ
  rw [hCut, hArg] at h
  exact h

/-- Every GOE upper entry has variance at least the off-diagonal variance. -/
theorem one_div_le_goeCoordinateVariance {n : ℕ} (k : UpperIndex n) :
    1/(n:ℝ) ≤ (goeCoordinateVariance k : ℝ) := by
  change 1/(n:ℝ) ≤ (if k.1.1 = k.1.2 then (2:ℝ) else 1)/(n:ℝ)
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg n)

/-- The GOE scalar tail uses the doubled diagonal variance uniformly. -/
theorem goeCoordinate_abs_tail_le {n : ℕ} (hn : 0 < n) (k : UpperIndex n) {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 (goeCoordinateVariance k)).real {x : ℝ | u < |x|} ≤
      2*Real.exp (-(n:ℝ)*u^2/4) := by
  let N := (n : ℝ)
  let v := (goeCoordinateVariance k : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hv : 0 < v := (one_div_pos.mpr hN).trans_le (one_div_le_goeCoordinateVariance k)
  refine (gaussianReal_abs_tail_le_variance hv hu).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hProd : (N*u^2/4)*(2*v) ≤ u^2 := calc
    _ ≤ (N*u^2/4)*(4/N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := mul_le_mul_of_nonneg_left (goeCoordinateVariance_le_two_div k) (by norm_num : (0:ℝ) ≤ 2)
      exact h.trans_eq (by ring)
    _ = _ := by field_simp
  have hu' : N*u^2/4 ≤ u^2/(2*v) := (le_div_iff₀ (mul_pos (by norm_num) hv)).mpr hProd
  have hneg := neg_le_neg hu'
  simpa only [neg_div, neg_mul] using hneg

/-- Complement of the manuscript's simultaneous Gaussian cutoff event. -/
def gaussianCutoffBad {n : ℕ} (ρ : ℝ) : Set (UpperEntries n) :=
  {w | ∃ k : UpperIndex n, (n : ℝ)^(-ρ) < |w k|}

/-- The Gaussian cutoff is a measurable finite union. -/
theorem measurableSet_gaussianCutoffBad (n : ℕ) (ρ : ℝ) :
    MeasurableSet (gaussianCutoffBad (n := n) ρ) := by
  have hEq : gaussianCutoffBad (n := n) ρ =
      ⋃ k : UpperIndex n, {w : UpperEntries n | (n:ℝ)^(-ρ) < |w k|} := by
    ext w
    simp [gaussianCutoffBad]
  rw [hEq]
  exact MeasurableSet.iUnion fun k => measurableSet_lt measurable_const (by fun_prop)

private theorem power_cutoff_sq {N ρ : ℝ} (hN : 0 < N) :
    N*(N^(-ρ))^2 = N^(1-2*ρ) := calc
  _ = N^(1:ℝ)*(N^(-ρ)*N^(-ρ)) := by rw [Real.rpow_one, pow_two]
  _ = N^(1+(-ρ+-ρ)) := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]
  _ = _ := congrArg (fun x : ℝ => N^x) (by ring)

/-- Exact Gaussian union-bound expression for the cutoff event. -/
theorem goe_gaussianCutoffBad_real_le {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
    (goe n).real (gaussianCutoffBad (n := n) ρ) ≤
      2*(n:ℝ)^2*Real.exp (-(n:ℝ)^(1-2*ρ)/4) := by
  let N := (n : ℝ)
  let v (k : UpperIndex n) := gaussianReal 0 (goeCoordinateVariance k)
  let T := {x : ℝ | N^(-ρ) < |x|}
  let S (k : UpperIndex n) := (Function.eval k : UpperEntries n → ℝ) ⁻¹' T
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have ht (k : UpperIndex n) : (goe n).real (S k) ≤ 2*Real.exp (-N^(1-2*ρ)/4) := by
    have hmap : (goe n).map (Function.eval k) = v k :=
      (measurePreserving_eval v k).map_eq
    unfold S
    rw [← map_measureReal_apply (measurable_pi_apply k) hT, hmap]
    have hb := goeCoordinate_abs_tail_le hn k (u := N^(-ρ)) (Real.rpow_nonneg hN.le _)
    have hPow : -N * (N^(-ρ))^2/4 = -N^(1-2*ρ)/4 := by
      rw [neg_mul, power_cutoff_sq hN]
    rw [hPow] at hb
    exact hb
  have hEq : gaussianCutoffBad (n := n) ρ = ⋃ k, S k := by
    ext w
    simp [gaussianCutoffBad, S, T, N]
  have hCard : (Fintype.card (UpperIndex n) : ℝ) ≤ N^2 := by
    change (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ)^2
    exact_mod_cast card_upperIndex_le_square n
  rw [hEq]
  calc
    _ ≤ ∑ k, (goe n).real (S k) := measureReal_iUnion_fintype_le S
    _ ≤ ∑ _k : UpperIndex n, 2*Real.exp (-N^(1-2*ρ)/4) := Finset.sum_le_sum fun k _ => ht k
    _ = (Fintype.card (UpperIndex n) : ℝ)*(2*Real.exp (-N^(1-2*ρ)/4)) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

/-- The fixed-label comparison law keeps the full GOE cutoff probability. -/
theorem conditionalLabelLaw_real_gaussianCutoffBad {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (ρ : ℝ) :
    (conditionalLabelLaw p law label).real (Prod.snd ⁻¹' gaussianCutoffBad (n := n) ρ) =
      (goe n).real (gaussianCutoffBad (n := n) ρ) := by
  have hpos := labelEntrySet_ne_zero_of_label_pos p law label hp
  let μ (k : UpperIndex n) := cond (scaledEntryLaw law n) (labelEntrySet ((n : ℝ)^(-p.ρ)) (label k))
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k => cond_isProbabilityMeasure (hpos k)
  have hmap : (conditionalLabelLaw p law label).map Prod.snd = goe n := by
    rw [conditionalLabelLaw_eq_pi_prod p law label hpos]
    exact (measurePreserving_snd : MeasurePreserving Prod.snd ((Measure.pi μ).prod (goe n)) (goe n)).map_eq
  rw [← map_measureReal_apply measurable_snd (measurableSet_gaussianCutoffBad n ρ), hmap]

/-- The same cutoff expression under the original unconditioned matrix law. -/
theorem jointWithGOE_gaussianCutoffBad_real_le {α : ℝ} (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
    (jointWithGOE law n).real (Prod.snd ⁻¹' gaussianCutoffBad (n := n) ρ) ≤
      2*(n:ℝ)^2*Real.exp (-(n:ℝ)^(1-2*ρ)/4) := by
  rw [← map_measureReal_apply measurable_snd (measurableSet_gaussianCutoffBad n ρ),
    jointWithGOE, measurePreserving_snd.map_eq]
  exact goe_gaussianCutoffBad_real_le hn ρ

/-- The polynomial factor in the Gaussian union bound is absorbed by a
stretched exponential for every cutoff exponent below one half. -/
theorem eventually_goe_gaussianCutoffBad_stretched_exp {ρ : ℝ} (hρ : ρ < 1/2) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (goe n).real (gaussianCutoffBad (n := n) ρ) < Real.exp (-c*(n:ℝ)^c) := by
  let δ := 1-2*ρ
  let c := min (δ/2) (1/8)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hc : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hcδ : c ≤ δ := (min_le_left _ _).trans (by linarith)
  have hconst : c ≤ 1/8 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  have hScale : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/δ) (1/8) (by norm_num)).comp hScale
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^2 * Real.exp (-(n:ℝ)^δ/8)) atTop (𝓝 0) := by
    refine hsmall.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hPow : ((n:ℝ)^δ)^(2/δ) = (n:ℝ)^2 := by
      rw [← Real.rpow_mul hN.le, show δ*(2/δ) = 2 by field_simp, Real.rpow_two]
    simp only [Function.comp_apply, hPow]
    congr 2
    ring
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn ht
  let N := (n : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNpos := zero_lt_one.trans_le hN
  calc
    _ ≤ 2*N^2*Real.exp (-N^δ/4) := goe_gaussianCutoffBad_real_le hn ρ
    _ = (2*N^2*Real.exp (-N^δ/8))*Real.exp (-N^δ/8) := by
      rw [mul_assoc (2*N^2), ← Real.exp_add]
      congr 2
      ring
    _ < Real.exp (-N^δ/8) := by
      have hfac : 2*N^2*Real.exp (-N^δ/8) < 1 := by linarith only [ht]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hfac (Real.exp_pos _)
    _ ≤ Real.exp (-c*N^c) := by
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hN hcδ)
        (Real.rpow_nonneg hNpos.le c) (by norm_num : (0:ℝ) ≤ 1/8)
      linarith only [hp]

/-- Adding the Gaussian cutoff costs its unconditional GOE probability
under every positive matrix label. -/
theorem conditionalLabelLaw_union_gaussianCutoffBad_real_le {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label)) (ρ : ℝ)
    (bad : Set (UpperEntries n × UpperEntries n)) :
    let μ := conditionalLabelLaw p law label
    μ.real (bad ∪ Prod.snd ⁻¹' gaussianCutoffBad (n := n) ρ) ≤
      μ.real bad + (goe n).real (gaussianCutoffBad (n := n) ρ) := by
  intro μ
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp.ne'
  exact (measureReal_union_le _ _).trans_eq
    (congrArg ((μ.real bad) + ·) (conditionalLabelLaw_real_gaussianCutoffBad p law label hp ρ))

/-- The stretched exponential also bounds the Gaussian exception in the
original joint matrix and GOE law. -/
theorem eventually_jointWithGOE_gaussianCutoffBad_stretched_exp {α ρ : ℝ}
    (law : EntryLaw α) (hρ : ρ < 1/2) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (jointWithGOE law n).real (Prod.snd ⁻¹' gaussianCutoffBad (n := n) ρ) <
        Real.exp (-c*(n:ℝ)^c) := by
  obtain ⟨c,hc,h⟩ := eventually_goe_gaussianCutoffBad_stretched_exp hρ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  rw [← map_measureReal_apply measurable_snd (measurableSet_gaussianCutoffBad n ρ),
    jointWithGOE, measurePreserving_snd.map_eq]
  exact hn

end LevyProbe
