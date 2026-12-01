module

public import Gaussian.ShortRangeClassicalRelativeIntegral
public import Gaussian.ShortRangeShortenedRigidityTransfer

/-! The observed classical frame gives every per-anchor native cutoff input. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Interval NNReal

namespace LevyProbe

/-- Use the original measured compact grid and real rates at the anchoring and
centering labels. The same logarithmic exterior force bound controls every
shifted force, and the exact derivative integrates on the closed time window. -/
theorem exists_shortRange_cutoffInputs_of_measuredClassicalRates
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n outerLeft outerRight : ℕ} {T : ℝ≥0}
    (Γ : Ω → DysonWindowPath n T) (hΓ : Measurable[ℱ 0] Γ)
    (rate : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ)) (hRate : Measurable[ℱ 0] rate)
    (X F : Ω → DysonWindowPath n T) (origin anchor : Fin n)
    (good : Set Ω) (N C E A B M : ℝ) :
    let hT := NNReal.coe_nonneg T
    let θ (s : ℝ) (w : Ω) := (rate w origin-rate w anchor) (projIcc (0:ℝ) (T:ℝ) hT s)
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      HasDerivWithinAt (fun s => Γ w (projIcc (0:ℝ) (T:ℝ) hT s) anchor-Γ w (projIcc (0:ℝ) (T:ℝ) hT s) origin)
        (rate w origin t-rate w anchor t) (Icc (0:ℝ) (T:ℝ)) t.val ∧
      |rate w origin t| ≤ B*M ∧ |rate w anchor t| ≤ B*M) →
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      Monotone (X w t) ∧ Monotone (Γ w t) ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |X w t i-(Γ w t i-Γ w t origin)| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |Γ w t i-Γ w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        (Nat.dist i.val j.val:ℝ) ≤ N*C*|Γ w t i-Γ w t j|) ∧
      ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |F w t i| ≤ A*M) →
    ∃ (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (ref : Ω → DysonWindowPath n T),
      Measurable[mΩ] center ∧ (∀ w, Continuous (fun t => θ t w)) ∧
      (∀ᵐ w ∂P, ∀ a b : Icc (0:ℝ) (T:ℝ), center w b-center w a = ∫ t in a.val..b.val, θ t w) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (center w)))) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (ref w))) ∧
      (∀ s : ℝ≥0, Measurable[ℱ s] (θ s)) ∧
      (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
        Monotone (X w t) ∧ Monotone (ref w t) ∧ ref w t anchor = 0 ∧
        (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |X w t i-center w t-ref w t i| ≤ E) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          |ref w t i-ref w t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ)) ∧
        (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          (Nat.dist i.val j.val:ℝ) ≤ N*C*|ref w t i-ref w t j|) ∧
        ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |F w t i-θ t.val w| ≤ (A+2*B)*M) := by
  intro hT θ hDynamics hGeometry
  let v (w : Ω) := rate w origin-rate w anchor
  have hV : Measurable[ℱ 0] v :=
    ((measurable_pi_apply origin).comp hRate).sub ((measurable_pi_apply anchor).comp hRate)
  refine exists_shortRange_classicalCutoffInputs (P:=P) Γ hΓ X F origin anchor v hV good
    N C E ((A+2*B)*M) ?_ ?_
  · filter_upwards [hDynamics] with w hw hGood t
    exact shortRange_classical_relative_integral hT
      (dysonWindowCoordinate anchor (Γ w)) (dysonWindowCoordinate origin (Γ w))
      (rate w anchor) (rate w origin) (fun s => (hw hGood s).1) t
  · filter_upwards [hDynamics,hGeometry] with w hv hG hGood t
    obtain ⟨hMonoX,hMonoΓ,hRig,hSpacUpper,hSpacLower,hForce⟩ := hG hGood t
    refine ⟨hMonoX,hMonoΓ,hRig,hSpacUpper,hSpacLower,fun i hi => ?_⟩
    change |F w t i-(rate w origin t-rate w anchor t)| ≤ (A+2*B)*M
    exact abs_shortRange_force_sub_classicalVelocity_le (hForce i hi)
      (hv hGood t).2.1 (hv hGood t).2.2

end LevyProbe
