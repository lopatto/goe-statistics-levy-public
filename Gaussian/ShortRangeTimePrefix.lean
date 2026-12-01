module

public import Gaussian.ShortRangeDyadicGrid
public import Mathlib.Probability.Process.Adapted

/-! Adapted closed conditions for a uniformly bounded prefix of a continuous path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The path has not strictly exceeded the cap on the monitored time prefix. -/
def shortRangePrefixGood {Ω : Type*} (Z : ℝ → Ω → ℝ) (C t : ℝ) : Set Ω :=
  {w | ∀ u ∈ Icc 0 (max 0 t), Z u w ≤ C}

theorem isOpen_shortRangePrefixBad {Ω : Type*} (Z : ℝ → Ω → ℝ)
    (C : ℝ) (w : Ω) (hZ : Continuous (fun t => Z t w)) :
    IsOpen {t | w ∉ shortRangePrefixGood Z C t} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  change ¬ ∀ u ∈ Icc 0 (max 0 t), Z u w ≤ C at ht
  push Not at ht
  obtain ⟨u,hu,hZu⟩ := ht
  by_cases h0 : u = 0
  · apply Filter.Eventually.of_forall
    intro v hv
    exact (not_le.mpr hZu) (hv u ⟨by linarith only [h0],by rw [h0]; exact le_max_left ..⟩)
  have hu₀ : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
  have hut : u ≤ t := (le_max_iff.mp hu.2).resolve_left (not_le.mpr hu₀)
  have hOpen : IsOpen {v | C < Z v w} := isOpen_lt continuous_const hZ
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hOpen u hZu
  obtain ⟨v,hv₁,hv₂⟩ := exists_between (max_lt hu₀ (sub_lt_self u hδ))
  have hv₀ : 0 ≤ v := (le_max_left ..).trans hv₁.le
  have hvZ : C < Z v w := hBall (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hv₂)]
    linarith only [(le_max_right 0 (u-δ)).trans_lt hv₁])
  filter_upwards [Ioi_mem_nhds (hv₂.trans_le hut)] with s hs hs'
  exact (not_le.mpr hvZ) (hs' v ⟨hv₀,hs.le.trans (le_max_right ..)⟩)

theorem measurableSet_shortRangePrefixGood {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ → Ω → ℝ) (C : ℝ) (t : ℝ≥0)
    (hZ : ∀ w, ContinuousOn (fun s => Z s w) (Icc 0 (t:ℝ)))
    (hM : ∀ s : ℝ≥0, Measurable[ℱ s] (Z s)) :
    MeasurableSet[ℱ t] (shortRangePrefixGood Z C t) := by
  let d (k j : ℕ) := matrixBrownianDyadicTime t k j
  have hd (k j : ℕ) : d k j ≤ t := by
    change matrixBrownianDyadicTime t k j ≤ t
    by_cases hj : j ≤ 2^k
    · exact (monotone_matrixBrownianDyadicTime t k hj).trans_eq (matrixBrownianDyadicTime_last t k)
    · have he : matrixBrownianDyadicTime t k j = matrixBrownianDyadicTime t k (2^k) := by
        simp only [matrixBrownianDyadicTime,min_eq_right (le_of_not_ge hj),min_self]
      exact (he.trans (matrixBrownianDyadicTime_last t k)).le
  have hEq : shortRangePrefixGood Z C t = ⋂ k : ℕ, ⋂ j : ℕ, {w | Z (d k j) w ≤ C} := by
    ext w
    rw [mem_iInter]
    simp only [shortRangePrefixGood,mem_ofPred_eq,max_eq_right t.coe_nonneg,mem_iInter]
    constructor
    · intro h k j
      exact h (d k j) ⟨(d k j).coe_nonneg,by exact_mod_cast hd k j⟩
    · intro h u hu
      by_contra! hCu
      obtain ⟨δ,hδ,hBall⟩ := Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous (hZ w)) (Z u w-C) (sub_pos.mpr hCu)
      obtain ⟨k,j,_,hNear⟩ := matrixBrownianShiftedDyadicTime_dense (0:ℝ≥0) t
        (by simpa only [NNReal.coe_zero,zero_add] using hu) hδ
      simp only [matrixBrownianShiftedDyadicTime,zero_add] at hNear
      have hNear' : dist (d k j : ℝ) u < δ := hNear
      have hAlmost := hBall (d k j) ⟨(d k j).coe_nonneg,by exact_mod_cast hd k j⟩ u hu hNear'
      rw [Real.dist_eq,abs_lt] at hAlmost
      linarith only [hAlmost.1,h k j]
  rw [hEq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun j =>
    measurableSet_le ((hM (d k j)).mono (ℱ.mono (hd k j)) le_rfl) measurable_const

end LevyProbe
