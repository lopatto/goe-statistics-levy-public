module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! On uniformly bounded probability spaces, a vanishing second moment
implies convergence of every positive absolute moment. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Real Topology

namespace LevyProbe

theorem tendsto_integral_abs_rpow_of_secondMoment {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    (hNorm : ∀ n x, |X n x| ≤ B)
    (hSecond : Tendsto (fun n => ∫ x, (X n x)^2 ∂(μ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |X n x|^s ∂(μ n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)^s⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδpow : δ^s = ε/2 := by
    unfold δ
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hs.ne',Real.rpow_one]
  let C := B^s / δ^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLim := hSecond.const_mul C
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with n hn
  let M (x : Ω n) : ℝ := |X n x|^s
  let S (x : Ω n) : ℝ := (X n x)^2
  have hM₀ (x : Ω n) : 0 ≤ M x := Real.rpow_nonneg (abs_nonneg _) _
  have hCap (x : Ω n) : M x ≤ B^s := Real.rpow_le_rpow (abs_nonneg _) (hNorm n x) hs.le
  have hMI : Integrable M (μ n) := by
    have hm : Measurable M :=
      ((Real.continuous_rpow_const hs.le).comp continuous_abs).measurable.comp (hX n)
    refine Integrable.of_bound hm.aestronglyMeasurable (B^s) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hM₀ x)]
    exact hCap x
  have hSI : Integrable S (μ n) := by
    have hm : Measurable S := (hX n).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (B^2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ S x from sq_nonneg _)]
    rw [show S x = |X n x|^2 from (sq_abs _).symm]
    exact pow_le_pow_left₀ (abs_nonneg _) (hNorm n x) 2
  have hBound (x : Ω n) : M x ≤ δ^s + C * S x := by
    by_cases hx : |X n x| ≤ δ
    · exact (Real.rpow_le_rpow (abs_nonneg _) hx hs.le).trans
        (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
    · have hδS : δ^2 ≤ S x := by
        rw [show S x = |X n x|^2 from (sq_abs _).symm]
        exact pow_le_pow_left₀ hδ.le (le_of_not_ge hx) 2
      have hd : B^s = C*δ^2 := by dsimp [C]; field_simp
      exact (hCap x).trans (hd ▸ (mul_le_mul_of_nonneg_left hδS hC).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hδ.le _)))
  have hInt : (∫ x, M x ∂(μ n)) ≤ δ^s+C*∫ x, S x ∂(μ n) := by
    have h := integral_mono hMI ((integrable_const (δ^s)).add (hSI.const_mul C)) hBound
    simpa [integral_add (integrable_const (δ^s)) (hSI.const_mul C),integral_const_mul,
      measureReal_def] using h
  have hNonneg : 0 ≤ ∫ x, M x ∂(μ n) := integral_nonneg fun x => hM₀ x
  change dist (∫ x, M x ∂(μ n)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hNonneg]
  refine hInt.trans_lt ?_
  rw [hδpow]
  linarith [mem_Iio.mp hn]

end LevyProbe
