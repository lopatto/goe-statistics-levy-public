module

public import Limiting.AngularArcCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The manuscript's value-plus-Euclidean-derivative norm on the unit arc. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

instance : Nonempty AngularUnitArc :=
  ⟨angularSegmentToArc ⟨0, le_rfl, zero_le_one⟩⟩

/-- The arc supremum of the value plus the arc supremum of the Euclidean weighted gradient. -/
def angularArcWeightedNorm (p r : ℝ) (F : AngularProfilePair) : ℝ :=
  sSup (Set.range fun u : AngularUnitArc => ‖(angularArcProfileComponents p r F u).1‖) +
    sSup (Set.range fun u : AngularUnitArc =>
      Real.sqrt (‖(angularArcProfileComponents p r F u).2.1‖ ^ 2 +
        ‖(angularArcProfileComponents p r F u).2.2‖ ^ 2))

theorem angularArcWeightedNorm_le_of_exponent {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : -1 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) :
    angularArcWeightedNorm p r F ≤ 12 * ‖F‖ := by
  let T := angularArcProfileComponents p r F
  have hT (u : AngularUnitArc) : ‖T u‖ ≤ 4 * ‖F‖ :=
    norm_angularArcProfileComponents_le_of_exponent hp hp₁ hr hs hs₁ F u
  have hv : (sSup (Set.range fun u : AngularUnitArc => ‖(T u).1‖)) ≤ 4 * ‖F‖ := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨u, rfl⟩
    exact (le_max_left _ _).trans (hT u)
  have hd : (sSup (Set.range fun u : AngularUnitArc => Real.sqrt (‖(T u).2.1‖ ^ 2 + ‖(T u).2.2‖ ^ 2))) ≤
      8 * ‖F‖ := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨u, rfl⟩
    have hL : ‖(T u).2.1‖ ≤ 4 * ‖F‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (hT u))
    have hR : ‖(T u).2.2‖ ≤ 4 * ‖F‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (hT u))
    have hNorm : 0 ≤ ‖F‖ := norm_nonneg _
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have ha := pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hR 2
    nlinarith
  unfold angularArcWeightedNorm
  exact (add_le_add hv hd).trans_eq (by ring)

theorem angularArcWeightedNorm_le {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : 0 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) :
    angularArcWeightedNorm p r F ≤ 12 * ‖F‖ :=
  angularArcWeightedNorm_le_of_exponent hp hp₁ hr (by linarith) hs₁ F

theorem norm_angularProfilePair_le_arcWeightedNorm_of_scale {p r a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : -1 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hScale : ∀ u : AngularUnitArc, a ≤ angularArcScale (u:ℂ)^(r+p-1))
    (F : AngularProfilePair) : ‖F‖ ≤ (2/a) * angularArcWeightedNorm p r F := by
  let T := angularArcProfileComponents p r F
  let V (u : AngularUnitArc) := ‖(T u).1‖
  let D (u : AngularUnitArc) := Real.sqrt (‖(T u).2.1‖ ^ 2 + ‖(T u).2.2‖ ^ 2)
  have hT (u : AngularUnitArc) : ‖T u‖ ≤ 4 * ‖F‖ :=
    norm_angularArcProfileComponents_le_of_exponent hp hp₁ hr hs hs₁ F u
  have hBoundV : BddAbove (Set.range V) := by
    refine ⟨4 * ‖F‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (le_max_left _ _).trans (hT u)
  have hBoundD : BddAbove (Set.range D) := by
    refine ⟨8 * ‖F‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hL : ‖(T u).2.1‖ ≤ 4 * ‖F‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (hT u))
    have hR : ‖(T u).2.2‖ ≤ 4 * ‖F‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (hT u))
    have hNorm : 0 ≤ ‖F‖ := norm_nonneg _
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have ha := pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hR 2
    nlinarith
  have hV (u : AngularUnitArc) : V u ≤ sSup (Set.range V) := le_csSup hBoundV (Set.mem_range_self u)
  have hD (u : AngularUnitArc) : D u ≤ sSup (Set.range D) := le_csSup hBoundD (Set.mem_range_self u)
  have hV₀ : 0 ≤ sSup (Set.range V) :=
    (norm_nonneg _).trans (hV (Classical.choice inferInstance))
  have hD₀ : 0 ≤ sSup (Set.range D) :=
    (Real.sqrt_nonneg _).trans (hD (Classical.choice inferInstance))
  apply norm_angularProfilePair_le_of_arc_bound_of_scale (add_nonneg hV₀ hD₀) hp hp₁ ha ha₁ hScale
  intro u
  change max (V u) (max ‖(T u).2.1‖ ‖(T u).2.2‖) ≤ sSup (Set.range V) + sSup (Set.range D)
  have hL : ‖(T u).2.1‖ ≤ D u := by
    apply (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).2
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hR : ‖(T u).2.2‖ ≤ D u := by
    apply (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).2
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact max_le ((hV u).trans (le_add_of_nonneg_right hD₀))
    ((max_le hL hR).trans ((hD u).trans (le_add_of_nonneg_left hV₀)))


theorem norm_angularProfilePair_le_arcWeightedNorm {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : 0 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) :
    ‖F‖ ≤ 2 * angularArcWeightedNorm p r F := by
  simpa only [div_one] using norm_angularProfilePair_le_arcWeightedNorm_of_scale hp hp₁ hr
    (by linarith) hs₁ zero_lt_one le_rfl
    (fun u => Real.one_le_rpow (angularArcScale_bounds u).1 hs) F

theorem norm_angularProfilePair_le_arcWeightedNorm_of_exponent {p r : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : -1 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) :
    ‖F‖ ≤ 4 * angularArcWeightedNorm p r F := by
  have h := norm_angularProfilePair_le_arcWeightedNorm_of_scale hp hp₁ hr hs hs₁
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (fun u => (rpow_angularArcScale_twoSided u hs hs₁).1) F
  norm_num at h
  exact h

/-- The unweighted supremum of a homogeneous profile on the manuscript's unit arc. -/
def angularArcValueNorm (p : ℝ) (F : AngularProfilePair) : ℝ :=
  sSup (Set.range fun u : AngularUnitArc =>
    ‖((angularArcScale (u:ℂ)^p : ℝ) : ℂ) * F.1 (angularArcToSegment u)‖)

theorem norm_angularProfilePair_value_le_arcValueNorm {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (F : AngularProfilePair) : ‖F.1‖ ≤ angularArcValueNorm p F := by
  let V (u : AngularUnitArc) := ‖((angularArcScale (u:ℂ)^p : ℝ) : ℂ) * F.1 (angularArcToSegment u)‖
  have hUp (u : AngularUnitArc) : V u ≤ 2*‖F.1‖ := by
    unfold V
    rw [norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (angularArcScale_bounds u).1) _)]
    exact mul_le_mul (rpow_angularArcScale_twoSided u (by linarith) hp₁).2
      (F.1.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
  have hB : BddAbove (range V) := ⟨2*‖F.1‖,fun v ⟨u,hu⟩ => hu ▸ hUp u⟩
  have hV (u : AngularUnitArc) : V u ≤ angularArcValueNorm p F := le_csSup hB (mem_range_self u)
  apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hV (Classical.choice inferInstance)))).2
  intro x
  let u := angularSegmentToArc x
  have h := hV u
  unfold V at h
  rw [angularArcToSegment_angularSegmentToArc, norm_mul,
    Complex.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (angularArcScale_bounds u).1) _)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (angularArcScale_bounds u).1 hp)).trans h

end LevyProbe
