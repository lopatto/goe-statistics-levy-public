module

public import Gaussian.DysonFixedLabelShortenedRigidity
public import Gaussian.ShortRangeClassicalCutoffGeometry

/-! Native shortened rigidity inherited from the exact common full path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal Interval

namespace LevyProbe

/-- The pathwise omission estimate and original mixed-curve rigidity give the
shortened rigidity needed by the finite-speed input event. Both use the same
closed-time fractional center curve and the origin is normalized to zero. -/
theorem ae_shortRange_shortened_rigidity_of_full
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {T : ℝ≥0}
    (X Z Γ : Ω → DysonWindowPath n T) (rate : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (origin : Fin n) (good : Set Ω) (band : Finset (Fin n)) {omission rig error : ℝ}
    (hSize : (T:ℝ)*omission+rig ≤ error) :
    let hT := NNReal.coe_nonneg T
    let γ (w : Ω) (t : ℝ) := Γ w (projIcc (0:ℝ) T hT t) origin
    (∀ᵐ w ∂P, w ∈ good → ‖X w-dysonWindowCenteredByRate hT (Z w) (rate w)‖ ≤ (T:ℝ)*omission) →
    (∀ᵐ w ∂P, w ∈ good → γ w 0 = 0 ∧
      (∀ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (T:ℝ)),
        HasDerivAt (γ w) (-rate w ⟨u,Ioo_subset_Icc_self hu⟩) u) ∧
      ∀ (t : Icc (0:ℝ) (T:ℝ)) i, i ∈ band → |Z w t i-Γ w t i| ≤ rig) →
    ∀ᵐ w ∂P, w ∈ good → ∀ (t : Icc (0:ℝ) (T:ℝ)) i, i ∈ band →
      |X w t i-(Γ w t i-Γ w t origin)| ≤ error := by
  intro hT γ hComp hFull
  filter_upwards [hComp,hFull] with w hW hΓ hGood t i hi
  obtain ⟨hZero,hDeriv,hRig⟩ := hΓ hGood
  have hCont : Continuous (γ w) :=
    ((continuous_apply origin).comp (Γ w).continuous).comp continuous_projIcc
  have hEq : γ w t.val = Γ w t origin := by
    change Γ w (projIcc (0:ℝ) T hT t.val) origin = _
    rw [projIcc_of_mem _ t.property]
  have hPoint := abs_shortRange_sub_centered_quantile_le hT (rate w) hCont.continuousOn
    hZero hDeriv (hW hGood) t i (Γ w t i) (hRig t i hi)
  rw [hEq] at hPoint
  exact hPoint.trans hSize

/-- The logarithmic rates at the two canonical labels and the native exterior
row bound give exactly the centered force needed by the stopped cutoff. -/
theorem abs_shortRange_force_sub_classicalVelocity_le {F m₀ mₐ A B M : ℝ}
    (hF : |F| ≤ A*M) (h₀ : |m₀| ≤ B*M) (hₐ : |mₐ| ≤ B*M) :
    |F-(m₀-mₐ)| ≤ (A+2*B)*M := by
  have hRate := (abs_sub m₀ mₐ).trans (add_le_add h₀ hₐ)
  exact (abs_sub F (m₀-mₐ)).trans ((add_le_add hF hRate).trans_eq (by ring))

end LevyProbe
