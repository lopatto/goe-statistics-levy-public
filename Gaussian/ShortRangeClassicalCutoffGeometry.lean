module

public import Gaussian.ShortRangeClassicalCutoffObservations

/-! The reference and force geometry inherited from the original common event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal Interval

namespace LevyProbe

/-- Recenter the original shortened path and the canonical classical grid at
one anchor without changing their rigidity error or either spacing inequality.
The force has the explicit relative classical center velocity. -/
theorem exists_shortRange_classicalCutoffInputs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n outerLeft outerRight : ℕ} {T : ℝ≥0} (Γ : Ω → DysonWindowPath n T)
    (hΓ : Measurable[ℱ 0] Γ) (X F : Ω → DysonWindowPath n T)
    (origin anchor : Fin n) (velocity : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (hVelocity : Measurable[ℱ 0] velocity) (good : Set Ω) (N C E H : ℝ) :
    let hT := NNReal.coe_nonneg T
    let start : Icc (0:ℝ) (T:ℝ) := ⟨0,left_mem_Icc.mpr hT⟩
    let v (s : ℝ) (w : Ω) := velocity w (projIcc (0:ℝ) T hT s)
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      (Γ w t anchor-Γ w t origin)-(Γ w start anchor-Γ w start origin) =
        ∫ s in (0:ℝ)..t.val, v s w) →
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      Monotone (X w t) ∧ Monotone (Γ w t) ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |X w t i-(Γ w t i-Γ w t origin)| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |Γ w t i-Γ w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        (Nat.dist i.val j.val:ℝ) ≤ N*C*|Γ w t i-Γ w t j|) ∧
      ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |F w t i-velocity w t| ≤ H) →
    ∃ (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (ref : Ω → DysonWindowPath n T),
      Measurable[mΩ] center ∧ (∀ w, Continuous (fun t => v t w)) ∧
      (∀ᵐ w ∂P, ∀ a b : Icc (0:ℝ) (T:ℝ), center w b-center w a = ∫ t in a.val..b.val, v t w) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (center w)))) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (ref w))) ∧
      (∀ s : ℝ≥0, Measurable[ℱ s] (v s)) ∧
      (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
        Monotone (X w t) ∧ Monotone (ref w t) ∧ ref w t anchor = 0 ∧
        (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |X w t i-center w t-ref w t i| ≤ E) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          |ref w t i-ref w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          (Nat.dist i.val j.val:ℝ) ≤ N*C*|ref w t i-ref w t j|) ∧
        ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |F w t i-v t.val w| ≤ H) := by
  intro hT start v hFTC hGeom
  obtain ⟨center,ref,hCenter,hVC,hCFTC,hCP,hRP,hVA,hRef,hCenterEq⟩ :=
    exists_shortRange_classicalCutoffObservations Γ hΓ origin anchor velocity hVelocity good hFTC
  refine ⟨center,ref,hCenter,hVC,.of_forall hCFTC,hCP,hRP,hVA,?_⟩
  filter_upwards [hGeom,hCenterEq] with w hw hCw hg t
  obtain ⟨hX,hΓM,hRig,hUpper,hLower,hForce⟩ := hw hg t
  have hRefAnchor : ref w t anchor = 0 := by rw [hRef,sub_self]
  have hRefMono : Monotone (ref w t) := by
    intro i j hij
    rw [hRef,hRef]
    exact sub_le_sub_right (hΓM hij) _
  have hDifference (i j : Fin n) : ref w t i-ref w t j = Γ w t i-Γ w t j := by
    rw [hRef,hRef]
    ring
  refine ⟨hX,hRefMono,hRefAnchor,?_,?_,?_,?_⟩
  · intro i hi
    rw [hCw hg t,hRef]
    convert hRig i hi using 2
    ring
  · intro i j hi hj
    rw [hDifference]
    exact hUpper i j hi hj
  · intro i j hi hj
    rw [hDifference]
    exact hLower i j hi hj
  · intro i hi
    change |F w t i-velocity w (projIcc (0:ℝ) T hT t.val)| ≤ H
    rw [projIcc_of_mem _ t.property]
    exact hForce i hi

end LevyProbe
