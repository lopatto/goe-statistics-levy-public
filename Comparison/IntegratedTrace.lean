module

public import Reduction.Transfer
import Gaussian.Subordination
import Reduction.SpectrumMeasurability
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the pointwise trace comparison

Compactness of the test support places every energy in the fixed comparison
interval once the matrix dimension is large. The deterministic spectral
bound at positive height justifies subtracting the two test integrals.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private theorem measurable_traceResolvent_im {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : α → UpperEntries n} {u : α → ℝ} (hX : Measurable X) (hu : Measurable u) (η : ℝ) :
    Measurable (fun a => (traceResolvent (X a) (u a) η).im) := by
  simp_rw [traceResolvent_im_eq_sum]
  refine (Finset.measurable_sum Finset.univ fun j _ => ?_).div_const _
  have hEigen : Measurable (fun a => eigenvalue (X a) j) := (measurable_eigenvalue j).comp hX
  fun_prop

private theorem norm_traceResolvent_im_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) : ‖(traceResolvent x E η).im‖ ≤ η⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [traceResolvent_im_eq_sum, Real.norm_of_nonneg (by positivity)]
  refine (div_le_iff₀ hn').2 ?_
  calc
    (∑ j, η / ((eigenvalue x j - E) ^ 2 + η ^ 2)) ≤ ∑ _j : Fin n, η⁻¹ := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        η / ((eigenvalue x j - E) ^ 2 + η ^ 2) ≤ η / η ^ 2 :=
          div_le_div_of_nonneg_left hη.le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
        _ = η⁻¹ := by field_simp
    _ = η⁻¹ * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private theorem integrable_traceTest_integrand {n m : ℕ} (hn : 0 < n)
    (law : Measure (UpperEntries n)) [IsProbabilityMeasure law] (E : ℝ) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    Integrable (fun a => F a * (∫ x,
      (∏ i, (traceResolvent x (E + a i / ((n : ℝ) * ρ)) η).im) / (Real.pi * ρ) ^ m ∂law)) := by
  let D := (Real.pi * ρ) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  let product (x : UpperEntries n) (a : Fin m → ℝ) :=
    (∏ i, (traceResolvent x (E + a i / ((n : ℝ) * ρ)) η).im) / D
  let B := η⁻¹ ^ m / D
  have hmeas : Measurable (fun p : UpperEntries n × (Fin m → ℝ) => product p.1 p.2) := by
    unfold product
    refine (Finset.measurable_prod Finset.univ fun i _ => ?_).div_const D
    have hai : Measurable (fun p : UpperEntries n × (Fin m → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurable_traceResolvent_im measurable_fst ((hai.div_const _).const_add E) η
  have hprod (x : UpperEntries n) (a : Fin m → ℝ) : ‖product x a‖ ≤ B := by
    unfold product B
    rw [norm_div, norm_prod, Real.norm_of_nonneg hD.le]
    refine div_le_div_of_nonneg_right ?_ hD.le
    calc
      (∏ i, ‖(traceResolvent x (E + a i / ((n : ℝ) * ρ)) η).im‖) ≤ ∏ _i : Fin m, η⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ =>
          norm_traceResolvent_im_le hn x _ hη)
      _ = _ := by simp
  have hinner : ∀ a, ‖∫ x, product x a ∂law‖ ≤ B := by
    intro a
    simpa using norm_integral_le_of_norm_le_const (μ := law) (ae_of_all law fun x => hprod x a)
  have hstrong : StronglyMeasurable (fun a => ∫ x, product x a ∂law) :=
    hmeas.stronglyMeasurable.integral_prod_left'
  change Integrable (fun a => F a * ∫ x, product x a ∂law)
  refine ((hF.integrable_of_hasCompactSupport hFc).norm.mul_const B).mono'
    (hF.measurable.mul hstrong.measurable).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hinner a) (norm_nonneg _)

private theorem eventually_unfolded_energies_mem {m : ℕ} {lo hi E ρ : ℝ}
    (hE : E ∈ Ioo lo hi) (hρ : 0 < ρ) {F : (Fin m → ℝ) → ℝ} (hFc : HasCompactSupport F) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ tsupport F, ∀ i, E + a i / ((n : ℝ) * ρ) ∈ Icc lo hi := by
  let δ := min (E - lo) (hi - E)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hE.1) (sub_pos.mpr hE.2)
  obtain ⟨R, hR, hbound⟩ := hFc.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (R / (δ * ρ))
  refine eventually_atTop.2 ⟨max 1 N, fun n hn a ha i => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left 1 N).trans hn
  have hn₂ : N ≤ n := (le_max_right 1 N).trans hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₁
  have hmed : R < (n : ℝ) * (δ * ρ) :=
    (div_lt_iff₀ (mul_pos hδ hρ)).1 (hN.trans_le (Nat.cast_le.mpr hn₂))
  have hscaled : |a i / ((n : ℝ) * ρ)| ≤ δ := by
    rw [abs_div, abs_of_pos (mul_pos hn' hρ), div_le_iff₀ (mul_pos hn' hρ)]
    calc
      |a i| ≤ ‖a‖ := norm_le_pi_norm a i
      _ ≤ R := hbound _ ha
      _ ≤ δ * ((n : ℝ) * ρ) := by simpa [mul_assoc, mul_comm, mul_left_comm] using hmed.le
  have hδ₁ : δ ≤ E - lo := min_le_left _ _
  have hδ₂ : δ ≤ hi - E := min_le_right _ _
  obtain ⟨hleft, hright⟩ := abs_le.mp hscaled
  exact ⟨by linarith, by linarith⟩

/-- `gtestimate`: the fixed-interval uniform comparison suffices for every smooth compact test. -/
theorem integratedTraceComparison : IntegratedTraceComparison := by
  intro H V lo hi E ρ τ m hH hV hE hρ _ _ _ htrace F hF hFc
  obtain ⟨c, C, hc, _, n₀, hcomparison⟩ := htrace
  let D := (Real.pi * ρ) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  let b (n : ℕ) := C * Real.rpow n (-c) / D
  have hFn : Integrable (fun a => ‖F a‖) := (hF.continuous.integrable_of_hasCompactSupport hFc).norm
  have hpow : Tendsto (fun n : ℕ => Real.rpow n (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hblim : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_const_nhds.mul hpow).div_const D
  refine squeeze_zero_norm' (a := fun n => (∫ a, ‖F a‖) * b n) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 n₀), eventually_unfolded_energies_mem hE hρ hFc]
      with n hn henergy
    have hn₁ : 0 < n := (le_max_left 1 n₀).trans hn
    have hn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
    let η := Real.rpow n (-1 - τ)
    have hη : 0 < η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) _
    let _ := hH n
    let _ := hV n
    have hHi := integrable_traceTest_integrand hn₁ (H n) E hρ hη hF.continuous hFc
    have hVi := integrable_traceTest_integrand hn₁ (V n) E hρ hη hF.continuous hFc
    change ‖traceTest (H n) E ρ η F - traceTest (V n) E ρ η F‖ ≤ _
    unfold traceTest
    rw [← integral_sub hHi hVi, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hFn.mul_const (b n)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ tsupport F
    · rw [← mul_sub, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [integral_div, integral_div, ← sub_div, norm_div, Real.norm_of_nonneg hD.le]
      exact div_le_div_of_nonneg_right (hcomparison n hn₀ hn₁ _ (henergy a ha)) hD.le
    · simp [image_eq_zero_of_notMem_tsupport ha]
  · simpa using tendsto_const_nhds.mul hblim

end LevyProbe
