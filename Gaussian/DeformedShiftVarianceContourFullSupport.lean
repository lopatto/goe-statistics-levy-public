module

public import Gaussian.DeformedShiftVarianceContourAreaSpatialCutoff

/-! The full retained area can be cut to a compact signed rectangle before
deforming its logarithmic primitive. This is an exact complex identity. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_eq_restriction_of_support
    {f χ : ℝ → ℝ} {S U : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hU : U ⊆ S)
    (hA : ∀ p ∈ S \ U, helfferDbarTwice f χ p.1 p.2=0) (K : ℂ → ℂ → ℂ) :
    deformedShiftVarianceContourAreaPair f f χ S S K =
      deformedShiftVarianceContourAreaPair f f χ U U K := by
  let A (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hOne (p : ℝ × ℝ) :
      (∫ q in S, A p*A q*K (z p) (z q)) = ∫ q in U, A p*A q*K (z p) (z q) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hU
    intro q hq
    rw [show A q=0 from hA q hq,mul_zero,zero_mul]
  unfold deformedShiftVarianceContourAreaPair
  change (∫ p in S, ∫ q in S, A p*A q*K (z p) (z q)) = ∫ p in U, ∫ q in U, A p*A q*K (z p) (z q)
  simp_rw [hOne]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hU
  intro p hp
  simp [show A p=0 from hA p hp]

theorem deformedShiftVarianceContourAreaPair_growing_eq_full_support
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (K : ℂ → ℂ → ℂ) :
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    let D := deformedShiftVarianceContourStrip (-(3*R)) (3*R) ε (2*R)
    let U := D true ∪ D false
    deformedShiftVarianceContourAreaPair f f χ S S K =
      deformedShiftVarianceContourAreaPair f f χ U U K := by
  intro f χ S D U
  have hU : U ⊆ S := fun p hp => (mem_deformedShiftVarianceContourStrip_union_iff hε p).mp hp |>.2.1
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  apply deformedShiftVarianceContourAreaPair_eq_restriction_of_support hS hU _ K
  intro p hp
  have hN : ¬(p.1 ∈ Icc (-(3*R)) (3*R) ∧ |p.2| ≤ 2*R) := fun h =>
    hp.2 ((mem_deformedShiftVarianceContourStrip_union_iff hε p).mpr ⟨h.1,hp.1,h.2⟩)
  by_cases hx : p.1 ∈ Icc (-(3*R)) (3*R)
  · have hY : 2*R < |p.2| := lt_of_not_ge (fun h => hN ⟨hx,h⟩)
    have hE := eventuallyEq_zero_scaledShiftCutoff hR hY
    have h₀ : χ p.2=0 := hE.eq_of_nhds
    have h₁ : deriv χ p.2=0 := hE.deriv_eq.trans (deriv_const p.2 0)
    simp [helfferDbarTwice,h₀,h₁]
  · have hX : 3*R < |p.1| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    obtain ⟨h₀,h₁,h₂⟩ := deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
      time density cutoff r hR ((by linarith only [hR] : 2*R ≤ 3*R).trans_lt hX)
    change f p.1 = 0 at h₀
    change deriv f p.1 = 0 at h₁
    change deriv (deriv f) p.1 = 0 at h₂
    simp [helfferDbarTwice,h₀,h₁,h₂]

end LevyProbe
