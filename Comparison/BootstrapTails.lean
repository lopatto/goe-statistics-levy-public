module

public import Comparison.BootstrapMoments
import Comparison.ExpectationBounds
import Comparison.ResolventHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint moments and Markov's inequality for a fixed interpolation parameter

The perturbed removal endpoint has small moments from its nearly microscopic
resolvent bound. At an arbitrary interpolation parameter an even moment bound
controls exceedances of both real coordinates of every entry.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

/-- `fpexpectation4`: the initial moment grows at most linearly in the dimension,
using the perturbed removal local bound at a suitably small positive exponent. -/
theorem initial_powerMoment_le_dimension {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (K : Set ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (near : NearEntries (perturbedLaw p law) K σ)
    (k : ℕ) (hk : 0 < k) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ E η : ℝ, E ∈ K → (n : ℝ)^(σ-1) ≤ η → ∀ proj i j,
        (∫ xw, resolventPowerValue k proj (interpolate p law 0 xw) i j E η ∂(jointWithGOE law n)) ≤ C*(n : ℝ) := by
  let q := 2*(k : ℝ)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq : 0 < q := by dsimp [q]; positivity
  let ε := 1/q
  have hε : 0 < ε := one_div_pos.mpr hq
  obtain ⟨C, hC, n₀, hnear⟩ := near ε q hε hq
  refine ⟨2+2*C, by positivity, n₀, fun n hn hnpos E η hE hη prog i j => ?_⟩
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hnpos
  have hN₁ : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hnpos
  have hηN : N⁻¹ ≤ η := by
    have h := Real.rpow_le_rpow_of_exponent_le hN₁ (show (-1:ℝ) ≤ σ-1 by linarith)
    exact (by simpa [Real.rpow_neg hN.le, Real.rpow_one] using h : N⁻¹ ≤ N^(σ-1)).trans hη
  have hη₀ : 0 < η := (inv_pos.mpr hN).trans_le hηN
  have hηinv : η⁻¹ ≤ N := by
    rw [← inv_inv N]
    exact (inv_le_inv₀ hη₀ (inv_pos.mpr hN)).2 hηN
  let μ := perturbedLaw p law n
  let f (x : UpperEntries n) := resolventPowerValue k prog x i j E η
  let bad := {x : UpperEntries n | N^ε < ‖resolventEntry x i j E η‖}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const
    (continuous_resolventEntry i j E η hη₀.ne').norm.measurable
  have hprob : μ.real bad ≤ C*N^(-q) := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (hnear n hn hnpos)
    intro x hx
    exact ⟨E, η, i, j, hE, hη₀, hη, hx⟩
  have hpow : (N^ε)^(2*k) = N := by
    rw [← Real.rpow_mul_natCast hN.le, Nat.cast_mul]
    norm_num
    have h : ε*(2*(k : ℝ)) = 1 := by dsimp [ε,q]; field_simp
    rw [h, Real.rpow_one]
  have hdet : ∀ x, ‖f x‖ ≤ N^(2*k)+1 := by
    intro x
    rw [Real.norm_of_nonneg (resolventPowerValue_nonneg k prog x i j E η)]
    exact resolventPowerValue_le k prog x i j E η
      ((norm_resolventEntry_le_inv_height x i j E hη₀).trans hηinv)
  have hgood : ∀ x ∉ bad, ‖f x‖ ≤ 2*N := by
    intro x hx
    rw [Real.norm_of_nonneg (resolventPowerValue_nonneg k prog x i j E η)]
    have h := resolventPowerValue_le k prog x i j E η (le_of_not_gt hx)
    rw [hpow] at h
    linarith
  have hint := norm_integral_le_good_bad (μ := μ) (f := f) hbad (by positivity) hgood hdet
  have hcoef : N^(2*k)+1 ≤ 2*N^(2*k) := by linarith [one_le_pow₀ hN₁ (n := 2*k)]
  have hdetProb : (N^(2*k)+1)*μ.real bad ≤ 2*C := by
    calc
      _ ≤ (2*N^(2*k))*(C*N^(-q)) := mul_le_mul hcoef hprob measureReal_nonneg (by positivity)
      _ = (2*C)*(N^(2*k)*N^(-q)) := by ring
      _ = _ := by
        have heq : N^(2*k) = N^q := by dsimp [q]; rw [← Real.rpow_natCast, Nat.cast_mul]; norm_num
        rw [heq, ← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, mul_one]
  have hf := measurable_resolventPowerValue k prog i j E hη₀
  change (∫ xw, f (interpolate p law 0 xw) ∂(jointWithGOE law n)) ≤ _
  rw [← integral_map (measurable_interpolate p law n 0).aemeasurable hf.aestronglyMeasurable]
  change (∫ x, f x ∂μ) ≤ (2+2*C)*N
  calc
    _ ≤ ‖∫ x, f x ∂μ‖ := le_abs_self _
    _ ≤ 2*N+(N^(2*k)+1)*μ.real bad := hint
    _ ≤ 2*N+2*C := add_le_add le_rfl hdetProb
    _ ≤ _ := by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hN₁)]

private theorem comparisonProjection_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Ω → ℂ) (b : Bool) {k : ℕ} {X : ℝ} (hX : 0 < X)
    (hF : Integrable (fun x => powerComparisonTest k (comparisonProjection b (F x))) μ) :
    μ.real {x | X < |comparisonProjection b (F x)|} ≤
      (∫ x, powerComparisonTest k (comparisonProjection b (F x)) ∂μ) / X^(2*k) := by
  let f x := powerComparisonTest k (comparisonProjection b (F x))
  let T := X^(2*k)
  let A := {x | X < |comparisonProjection b (F x)|}
  let B := {x | T ≤ f x}
  have hT : 0 < T := by dsimp [T]; positivity
  have hsubset : A ⊆ B := by
    intro x hx
    change T ≤ f x
    unfold f T
    rw [powerComparisonTest_eq_abs]
    exact (pow_le_pow_left₀ hX.le hx.le _).trans (le_add_of_nonneg_right zero_le_one)
  apply (le_div_iff₀ hT).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hT.le).trans ?_
  exact mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => zero_le_one.trans (one_le_powerComparisonTest k _)) hF T

/-- `probabilitygijgammaestimate`: Markov's inequality and a union over the
entries and both projections at a fixed interpolation parameter. -/
theorem interpolated_entry_tail_le_of_powerMoments {α : ℝ} {n : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (k : ℕ) (E γ : ℝ) {η X M : ℝ}
    (hη : 0 < η) (hX : 0 < X)
    (hMoment : ∀ b i j, (∫ xw, resolventPowerValue k b (interpolate p law γ xw) i j E η
      ∂(jointWithGOE law n)) ≤ M) :
    (jointWithGOE law n).real {xw | ∃ i j,
      2*X < ‖resolventEntry (interpolate p law γ xw) i j E η‖} ≤ (2*(n : ℝ)^2)*(M / X^(2*k)) := by
  let μ := jointWithGOE law n
  let G (i j : Fin n) (xw : UpperEntries n × UpperEntries n) :=
    resolventEntry (interpolate p law γ xw) i j E η
  let S (w : Bool × Fin n × Fin n) := {xw | X < |comparisonProjection w.1 (G w.2.1 w.2.2 xw)|}
  have hS : {xw | ∃ i j, 2*X < ‖G i j xw‖} ⊆ ⋃ w, S w := by
    rintro xw ⟨i,j,hG⟩
    by_cases hb : X < |comparisonProjection true (G i j xw)|
    · exact mem_iUnion.2 ⟨(true, i, j), hb⟩
    · refine mem_iUnion.2 ⟨(false, i, j), ?_⟩
      change X < |comparisonProjection false (G i j xw)|
      linarith [norm_le_abs_comparisonProjections (G i j xw), le_of_not_gt hb]
  change μ.real {xw | ∃ i j, 2*X < ‖G i j xw‖} ≤ _
  calc
    _ ≤ μ.real (⋃ w, S w) := measureReal_mono hS
    _ ≤ ∑ w, μ.real (S w) := measureReal_iUnion_fintype_le S
    _ ≤ ∑ _w : Bool × Fin n × Fin n, M / X^(2*k) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hInt := integrable_comp_resolventPowerValue μ (measurable_interpolate p law n γ)
        k w.1 w.2.1 w.2.2 E hη
      exact (comparisonProjection_tail_le (G w.2.1 w.2.2) w.1 hX hInt).trans
        (div_le_div_of_nonneg_right (hMoment w.1 w.2.1 w.2.2) (by positivity))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

end LevyProbe
