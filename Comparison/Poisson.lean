module

public import Reduction.Transfer
import Gaussian.Subordination
import Reduction.SpectrumMeasurability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spectral identity for Poisson smoothing

Expanding the product of scalar Poisson kernels gives ordinary spectral tests.
At positive height the kernel is bounded, so an integrable test permits Fubini
with any probability law on the matrix entries.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

theorem poissonKernel_nonneg {h : ℝ} (hh : 0 ≤ h) (y : ℝ) : 0 ≤ poissonKernel h y :=
  div_nonneg hh (by positivity)

theorem poissonKernel_le {h : ℝ} (hh : 0 < h) (y : ℝ) :
    poissonKernel h y ≤ 1 / (Real.pi * h) := by
  calc
    poissonKernel h y ≤ h / (Real.pi * h ^ 2) := by
      unfold poissonKernel
      exact div_le_div_of_nonneg_left hh.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) Real.pi_pos.le)
    _ = 1 / (Real.pi * h) := by field_simp

private theorem poissonKernel_scaled {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (y : ℝ) :
    poissonKernel (c * h) (c * y) = (h / (y ^ 2 + h ^ 2)) / (Real.pi * c) := by
  have hd : 0 < y ^ 2 + h ^ 2 := by positivity
  unfold poissonKernel
  rw [mul_pow, mul_pow, ← mul_add]
  field_simp

private theorem sum_poissonKernel_eq_trace {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E : ℝ) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (a : ℝ) :
    (∑ j, poissonKernel ((n : ℝ) * ρ * η) ((n : ℝ) * ρ * (eigenvalue x j - E) - a)) =
      (traceResolvent x (E + a / ((n : ℝ) * ρ)) η).im / (Real.pi * ρ) := by
  let c := (n : ℝ) * ρ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := mul_pos hn' hρ
  have hscale (j : Fin n) :
      c * (eigenvalue x j - E) - a = c * (eigenvalue x j - (E + a / c)) := by
    field_simp
    ring
  change (∑ j, poissonKernel (c * η) (c * (eigenvalue x j - E) - a)) = _
  simp_rw [hscale, poissonKernel_scaled hc hη]
  rw [← Finset.sum_div, traceResolvent_im_eq_sum]
  have hfactor : Real.pi * c = (n : ℝ) * (Real.pi * ρ) := by dsimp [c]; ring
  rw [hfactor, div_div]

private theorem norm_prod_poissonKernel_le {m : ℕ} {h : ℝ} (hh : 0 < h)
    (y : Fin m → ℝ) : ‖∏ i, poissonKernel h (y i)‖ ≤ (1 / (Real.pi * h)) ^ m := by
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => poissonKernel_nonneg hh.le (y i)))]
  calc
    (∏ i, poissonKernel h (y i)) ≤ ∏ _i : Fin m, 1 / (Real.pi * h) :=
      Finset.prod_le_prod₀ (fun i _ => poissonKernel_nonneg hh.le (y i))
        (fun i _ => poissonKernel_le hh (y i))
    _ = _ := by simp

private theorem integral_finite_weighted_sum {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν]
    {F : β → ℝ} (hF : Measurable F) (hFint : Integrable F ν)
    (weight : ι → α → β → ℝ) (B : ℝ) (hweight_bound : ∀ j x a, ‖weight j x a‖ ≤ B)
    (hweight_meas : ∀ j, Measurable (fun p : α × β => weight j p.1 p.2)) :
    (∫ x, ∑ j, ∫ a, F a * weight j x a ∂ν ∂μ) =
      ∫ a, F a * (∫ x, ∑ j, weight j x a ∂μ) ∂ν := by
  have hsection (j : ι) (x : α) : Integrable (fun a => F a * weight j x a) ν := by
    have hpair : Measurable (fun a : β => (x, a)) :=
      (measurable_const (a := x)).prodMk measurable_id
    have hw : Measurable (fun a => weight j x a) := (hweight_meas j).comp hpair
    refine (hFint.norm.mul_const B).mono' (hF.mul hw).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hweight_bound j x a) (norm_nonneg _)
  have hjoint (j : ι) : Integrable (fun p : α × β => F p.2 * weight j p.1 p.2) (μ.prod ν) := by
    have hmeas : Measurable (fun p : α × β => F p.2) := hF.comp measurable_snd
    refine ((hFint.norm.mul_const B).comp_snd μ).mono'
      (hmeas.mul (hweight_meas j)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hweight_bound j p.1 p.2) (norm_nonneg _)
  calc
    (∫ x, ∑ j, ∫ a, F a * weight j x a ∂ν ∂μ) =
        ∫ x, ∫ a, ∑ j, F a * weight j x a ∂ν ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact (integral_finsetSum Finset.univ (fun j _ => hsection j x)).symm
    _ = ∫ a, ∫ x, ∑ j, F a * weight j x a ∂μ ∂ν :=
      integral_integral_swap (integrable_finsetSum _ (fun j _ => hjoint j))
    _ = _ := by simp_rw [← Finset.mul_sum, integral_const_mul]

/-- `gtestimate`: the exact smoothed ordinary test equals its integrated resolvent form. -/
theorem poissonProductIdentity : PoissonProductIdentity := by
  classical
  intro n m hn _ law hlaw E ρ η hρ hη F hF hFc
  let _ := hlaw
  let h := (n : ℝ) * ρ * η
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := mul_pos (mul_pos hn' hρ) hη
  let B := (1 / (Real.pi * h)) ^ m
  let weight (js : Fin m → Fin n) (x : UpperEntries n) (a : Fin m → ℝ) :=
    ∏ i, poissonKernel h ((n : ℝ) * ρ * (eigenvalue x (js i) - E) - a i)
  have hweight_bound (js : Fin m → Fin n) (x : UpperEntries n) (a : Fin m → ℝ) :
      ‖weight js x a‖ ≤ B := norm_prod_poissonKernel_le hh _
  have hkernel_meas : Measurable (poissonKernel h) := by
    unfold poissonKernel
    fun_prop
  have hweight_meas (js : Fin m → Fin n) :
      Measurable (fun p : UpperEntries n × (Fin m → ℝ) => weight js p.1 p.2) := by
    unfold weight
    refine Finset.measurable_prod _ fun i _ => hkernel_meas.comp ?_
    have hx : Measurable (fun p : UpperEntries n × (Fin m → ℝ) => eigenvalue p.1 (js i)) :=
      (measurable_eigenvalue (js i)).comp measurable_fst
    have ha : Measurable (fun p : UpperEntries n × (Fin m → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((hx.sub_const E).const_mul ((n : ℝ) * ρ)).sub ha
  have hweight_sum (x : UpperEntries n) (a : Fin m → ℝ) :
      (∑ js, weight js x a) =
        (∏ i, (traceResolvent x (E + a i / ((n : ℝ) * ρ)) η).im) / (Real.pi * ρ) ^ m := by
    rw [show (∑ js, weight js x a) = ∏ i, ∑ j,
        poissonKernel h ((n : ℝ) * ρ * (eigenvalue x j - E) - a i) from
      (Fintype.prod_sum (fun (i : Fin m) (j : Fin n) =>
        poissonKernel h ((n : ℝ) * ρ * (eigenvalue x j - E) - a i))).symm]
    simp_rw [h, sum_poissonKernel_eq_trace hn x E hρ hη]
    rw [Finset.prod_div_distrib]
    simp
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  unfold ordinaryTest poissonSmooth traceTest
  change (∫ x, ∑ js : Fin m → Fin n, ∫ a, F a * weight js x a ∂volume ∂law) = _
  rw [integral_finite_weighted_sum hF.continuous.measurable hFint weight B hweight_bound hweight_meas]
  simp_rw [hweight_sum]

end LevyProbe
