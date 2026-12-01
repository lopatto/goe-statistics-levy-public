module

public import Limiting.AngularWeightedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The closed angular graph is the completion of continuously differentiable segment profiles. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Real Topology

namespace LevyProbe

/-- The center of the unit angular segment. -/
def angularSegmentCenter : AngularSegment := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem angularCenterWeight_nonneg (x : ℝ) : 0 ≤ angularCenterWeight x := abs_nonneg _

theorem continuous_angularCenterWeight_rpow {r : ℝ} (hr : 0 < r) :
    Continuous (fun x => angularCenterWeight x ^ r) := by
  apply Continuous.rpow_const
  · unfold angularCenterWeight
    fun_prop
  · exact fun _ => Or.inr hr.le

/-- The normalized function and its weighted derivative for a smooth segment profile. -/
def angularC1Pair {r : ℝ} (hr : 0 < r) {f d : ℝ → ℂ} (hf : Continuous f) (hd : Continuous d) :
    AngularProfilePair :=
  (⟨fun x => f (x : ℝ), hf.comp continuous_subtype_val⟩,
   ⟨fun x => ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) * d (x : ℝ),
    ((Complex.continuous_ofReal.comp (continuous_angularCenterWeight_rpow hr)).mul hd).comp
      continuous_subtype_val⟩)

/-- Segment profiles admitting a continuously differentiable extension to the real line. -/
def angularC1Pairs {r : ℝ} (hr : 0 < r) : Set AngularProfilePair :=
  {F | ∃ (f d : ℝ → ℂ) (hf : Continuous f) (hd : Continuous d),
    (∀ x, HasDerivAt f (d x) x) ∧ F = angularC1Pair hr hf hd}

theorem angularC1Pair_mem_graph {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {f d : ℝ → ℂ}
    (hf : Continuous f) (hd : Continuous d) (hderiv : ∀ x, HasDerivAt f (d x) x) :
    angularC1Pair hr hf hd ∈ angularWeightedGraphSpace hr₁ := by
  let F := angularC1Pair hr hf hd
  apply (mem_angularWeightedGraphSpace_iff hr₁ F).2
  refine ⟨?_, ?_⟩
  · intro x
    have hInt : (∫ t in (0 : ℝ)..(x : ℝ), angularUnweight r F.2 t) =
        ∫ t in (0 : ℝ)..(x : ℝ), d t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1 / 2)] with t hMid ht
      rw [uIoc_of_le x.property.1] at ht
      let y : AngularSegment := ⟨t, ht.1.le, ht.2.trans x.property.2⟩
      have hQ : 0 < angularCenterWeight t := by
        apply abs_pos.mpr
        intro he
        exact hMid (by linarith)
      change ((angularCenterWeight t ^ (-r) : ℝ) : ℂ) * F.2 (clampAngularSegment (y : ℝ)) = _
      rw [clampAngularSegment_coe]
      change ((angularCenterWeight t ^ (-r) : ℝ) : ℂ) *
        (((angularCenterWeight t ^ r : ℝ) : ℂ) * d t) = _
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one, one_mul]
    change f (x : ℝ) = f 0 + ∫ t in (0 : ℝ)..(x : ℝ), angularUnweight r F.2 t
    rw [hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hd.intervalIntegrable _ _)]
    ring
  · change ((angularCenterWeight (1 / 2) ^ r : ℝ) : ℂ) * d (1 / 2) = 0
    simp [angularCenterWeight, Real.zero_rpow hr.ne']

private def regularizeAngularDerivative {r ε : ℝ} (D : C(AngularSegment, ℂ)) (x : ℝ) : ℂ :=
  ((angularCenterWeight x ^ r + ε : ℝ) : ℂ)⁻¹ * D (clampAngularSegment x)

private theorem continuous_regularizeAngularDerivative {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (D : C(AngularSegment, ℂ)) : Continuous (regularizeAngularDerivative (r := r) (ε := ε) D) := by
  have hQ : ∀ t : ℝ, (↑(angularCenterWeight t ^ r + ε) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos
      (Real.rpow_nonneg (angularCenterWeight_nonneg t) _) hε).ne'
  have hC : Continuous (fun t : ℝ => (↑(angularCenterWeight t ^ r + ε) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_angularCenterWeight_rpow hr).add continuous_const)
  exact (hC.inv₀ hQ).mul (D.continuous.comp continuous_clampAngularSegment)

private theorem norm_angularCenterWeight_regularization_difference {q ε : ℝ} (hq : 0 ≤ q)
    (hε : 0 < ε) (w : ℂ) :
    ‖w - (q : ℂ) * ((q + ε : ℝ) : ℂ)⁻¹ * w‖ = (ε / (q + ε)) * ‖w‖ := by
  have hS := add_pos_of_nonneg_of_pos hq hε
  have hEq : w - (q : ℂ) * ((q + ε : ℝ) : ℂ)⁻¹ * w = ((ε / (q + ε) : ℝ) : ℂ) * w := by
    push_cast
    have hNZ : (q : ℂ) + (ε : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    field_simp [hNZ]
    ring
  rw [hEq, norm_mul, Complex.norm_of_nonneg (div_nonneg hε.le hS.le)]

/-- Every compatible graph pair is uniformly approximable by smooth segment profiles. -/
theorem closure_angularC1Pairs_eq_graph {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    closure (angularC1Pairs hr) = (angularWeightedGraphSpace hr₁ : Set AngularProfilePair) := by
  apply Subset.antisymm
  · apply closure_minimal ?_ (isClosed_angularWeightedGraphSpace hr₁)
    rintro F ⟨f, d, hf, hd, hderiv, rfl⟩
    exact angularC1Pair_mem_graph hr hr₁ hf hd hderiv
  · intro F hF
    obtain ⟨hCompat, hMid⟩ := (mem_angularWeightedGraphSpace_iff hr₁ F).1 hF
    let P := angularWeightedPrimitiveCLM hr₁
    let D := F.2
    have hD₀ : D angularSegmentCenter = 0 := hMid
    apply Metric.mem_closure_iff.mpr
    intro e he
    let b := e / (2 * (‖P‖ + 1))
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp D.continuous.continuousAt b hb
    let ε := δ ^ r * b / (‖D‖ + 1)
    have hε : 0 < ε := by unfold ε; positivity
    let d := regularizeAngularDerivative (r := r) (ε := ε) D
    let f (x : ℝ) := F.1 ⟨0, le_refl _, zero_le_one⟩ + ∫ t in (0 : ℝ)..x, d t
    have hd : Continuous d := continuous_regularizeAngularDerivative hr hε D
    have hDer (x : ℝ) : HasDerivAt f (d x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
        hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).const_add _
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hDer x).continuousAt
    let G := angularC1Pair hr hf hd
    have hG := (mem_angularWeightedGraphSpace_iff hr₁ G).1 (angularC1Pair_mem_graph hr hr₁ hf hd hDer)
    have hD : ‖D - G.2‖ ≤ b := by
      refine (ContinuousMap.norm_le _ hb.le).2 fun x => ?_
      have hq : 0 ≤ angularCenterWeight (x : ℝ) ^ r :=
        Real.rpow_nonneg (angularCenterWeight_nonneg _) _
      change ‖D x - ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ) *
        (((angularCenterWeight (x : ℝ) ^ r + ε : ℝ) : ℂ)⁻¹ * D (clampAngularSegment (x : ℝ)))‖ ≤ b
      rw [clampAngularSegment_coe, ← mul_assoc, norm_angularCenterWeight_regularization_difference hq hε]
      by_cases hx : dist x angularSegmentCenter < δ
      · have h := hClose hx
        rw [hD₀, dist_zero_right] at h
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (add_pos_of_nonneg_of_pos hq hε)).2
          (le_add_of_nonneg_left hq))).trans h.le
      · have hQ : δ ≤ angularCenterWeight (x : ℝ) := by
          have hDist : angularCenterWeight (x : ℝ) = 2 * dist x angularSegmentCenter := by
            change |2 * (x : ℝ) - 1| = 2 * dist (x : ℝ) (1 / 2)
            rw [Real.dist_eq, show 2 * (x : ℝ) - 1 = 2 * ((x : ℝ) - 1 / 2) by ring,
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hDist]
          linarith [le_of_not_gt hx]
        have hBase := Real.rpow_pos_of_pos hδ r
        have hQ' := Real.rpow_le_rpow hδ.le hQ hr.le
        calc
          _ ≤ (ε / δ ^ r) * ‖D‖ := mul_le_mul
            (div_le_div_of_nonneg_left hε.le hBase (hQ'.trans (le_add_of_nonneg_right hε.le)))
            (D.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
          _ ≤ b := by
            have heq : ε / δ ^ r = b / (‖D‖ + 1) := by
              unfold ε
              field_simp [hBase.ne']
            rw [heq, div_mul_eq_mul_div]
            exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hZero : G.1 ⟨0, le_refl _, zero_le_one⟩ = F.1 ⟨0, le_refl _, zero_le_one⟩ := by
      change f 0 = _
      simp [f]
    have hDiff : F.1 - G.1 = P (D - G.2) := by
      rw [map_sub]
      ext x
      change F.1 x - G.1 x = angularWeightedPrimitive hr₁ F.2 x - angularWeightedPrimitive hr₁ G.2 x
      rw [hCompat x, hG.1 x, hZero]
      ring
    have hBound := P.le_opNorm_of_le hD
    refine ⟨G, ⟨f, d, hf, hd, hDer, rfl⟩, ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    change max ‖F.1 - G.1‖ ‖D - G.2‖ < e
    rw [hDiff, max_lt_iff]
    have hb₂ : (‖P‖ + 1) * b = e / 2 := by unfold b; field_simp
    constructor
    · exact hBound.trans_lt (by nlinarith [norm_nonneg P])
    · exact hD.trans_lt (by nlinarith [norm_nonneg P])

end LevyProbe
