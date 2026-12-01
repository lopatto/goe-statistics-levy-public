module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A normalized clipping deficit for a random positive initial Vandermonde. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LevyProbe

/-- For a positive almost-sure initial Vandermonde square, the expected clipping deficit divided
by the logarithmic threshold tends to zero. No integrability of the unclipped logarithm is needed. -/
theorem tendsto_integral_normalized_clip_deficit_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : Ω → ℝ} (hQ : AEMeasurable Q P)
    (hPos : ∀ᵐ ω ∂P, 0 < Q ω) {b : ℝ} (hb : 1 ≤ b) :
    let a (k : ℕ) := Real.exp (-((k : ℝ)+1))
    let G (k : ℕ) (ω : Ω) :=
      (Real.log b - Real.log (max (a k / 2) (min b (Q ω)))) / ((k : ℝ)+1)
    Tendsto (fun k => ∫ ω, G k ω ∂P) atTop (𝓝 0) := by
  intro a G
  let M := Real.log b + Real.log 2 + 1
  have hA (k : ℕ) : 0 < a k := Real.exp_pos _
  have hA₁ (k : ℕ) : a k < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (by positivity))
  have hA₂ (k : ℕ) : a k/2 ≤ b := (by linarith [hA₁ k] : a k/2 ≤ 1).trans hb
  have hLogA (k : ℕ) : Real.log (a k/2) = -((k : ℝ)+1) - Real.log 2 := by
    rw [Real.log_div (hA k).ne' (by norm_num)]
    unfold a
    rw [Real.log_exp]
  have hMeas (k : ℕ) : AEStronglyMeasurable (G k) P := by
    have hC : Continuous (fun z : ℝ => max (a k/2) (min b z)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hLC : Continuous (fun z : ℝ => Real.log (max (a k/2) (min b z))) :=
      hC.log fun _ => ((half_pos (hA k)).trans_le (le_max_left _ _)).ne'
    exact ((aemeasurable_const.sub (hLC.measurable.comp_aemeasurable hQ)).div_const _).aestronglyMeasurable
  have hNonneg (k : ℕ) (ω : Ω) : 0 ≤ G k ω := by
    unfold G
    refine div_nonneg (sub_nonneg.2 (Real.log_le_log ?_ (max_le (hA₂ k) (min_le_left _ _)))) (by positivity)
    exact (half_pos (hA k)).trans_le (le_max_left _ _)
  have hBound (k : ℕ) : ∀ᵐ ω ∂P, ‖G k ω‖ ≤ M := ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg k ω)]
    unfold G
    refine (div_le_iff₀ (by positivity : 0 < (k : ℝ)+1)).2 ?_
    have hLower := Real.log_le_log (half_pos (hA k))
      (le_max_left (a k/2) (min b (Q ω)))
    rw [hLogA] at hLower
    have hV := add_nonneg (Real.log_nonneg hb) (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
    unfold M
    nlinarith [mul_nonneg hV (show 0 ≤ (k : ℝ) by positivity)]
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun k => G k ω) atTop (𝓝 0) := by
    filter_upwards [hPos] with ω hω
    let c := min b (Q ω)
    have hc : 0 < c := lt_min (zero_lt_one.trans_le hb) hω
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log (2*c))
    have hEventually : ∀ᶠ k in atTop, a k/2 ≤ c := eventually_atTop.2 ⟨N, fun k hk => by
      have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hExp : Real.exp (-((k : ℝ)+1)) < Real.exp (Real.log (2*c)) :=
        Real.exp_lt_exp.2 (by linarith)
      rw [Real.exp_log (by positivity)] at hExp
      unfold a
      linarith⟩
    have hZero : Tendsto (fun k : ℕ => (Real.log b - Real.log c) / ((k : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [one_div, ← div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := Real.log b - Real.log c)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply hZero.congr'
    filter_upwards [hEventually] with k hk
    unfold G
    change _ = (Real.log b - Real.log (max (a k/2) c)) / ((k : ℝ)+1)
    rw [max_eq_right hk]
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun _ => M) hMeas (integrable_const M) hBound hLim)

end LevyProbe
