module

public import Gaussian.ShortRangeExteriorPrimitiveDerivative
public import Gaussian.ShortRangeExteriorForceBounds
public import Gaussian.ShortRangeExteriorForcePrefix
public import Gaussian.PositiveTimePathLabelLipschitz

/-! Exact bounded Lipschitz exterior signals from the full Dyson label interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal

namespace LevyProbe

/-- The full common-signal label interpolation contracts the initial distance in the
supremum path norm, by the finite ordered Dyson variation. -/
theorem lipschitzWith_fullDysonWindowInterpolation_sup {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x y : Fin n → ℝ} {B : DysonWindowPath n T} {Z : I → DysonWindowPath n T}
    (hZ : Continuous Z)
    (hG : ∀ a, ((dysonInterpolateInitial a.val x y,B),Z a) ∈ dysonWindowSolutionGraph n hT) :
    LipschitzWith ‖x-y‖₊ Z := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  choose D hD hb using fun a => exists_fullDysonWindowInterpolation_pathDerivative_bounded hT hZ hG a
  have hd (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun b : ℝ => Z (q b)) (D (q a)) (Icc 0 1) a := by
    have hh := hD (q a)
    rwa [show (q a).val = a from congrArg Subtype.val (projIcc_of_mem _ ha)] at hh
  have hLim (a : ℝ) (_ : a ∈ Icc (0:ℝ) 1) : ‖D (q a)‖ ≤ ‖x-y‖ := hb (q a)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hLim (convex_Icc (0:ℝ) 1)
    b.property a.property
  rw [show q a.val = a from projIcc_of_mem _ a.property,show q b.val = b from projIcc_of_mem _ b.property] at hh
  rw [dist_eq_norm,show dist a b = dist a.val b.val from rfl,dist_eq_norm]
  exact hh

/-- The actual exterior force satisfies the global label Lipschitz estimate and has
an exact bounded primitive derivative. The positive-time derivative of the scalar
physical center rate is the only derivative input at the initial boundary. -/
theorem exists_shortRangeExteriorPrimitiveInput {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) {N δ : ℝ}
    (hN : 0 ≤ N) (hδ : 0 < δ)
    {x y : Fin n → ℝ} {B : DysonWindowPath n T} {Z : I → DysonWindowPath n T}
    (hZ : Continuous Z)
    (hFull : ∀ a, ((dysonInterpolateInitial a.val x y,B),Z a) ∈ dysonWindowSolutionGraph n hT.le)
    (m : I → C(Icc (0:ℝ) T,ℝ)) (d : I → ℝ → ℝ) {M : ℝ≥0}
    (hPoint : ∀ a : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
      HasDerivWithinAt (fun b : ℝ => m (projIcc 0 1 zero_le_one b) t) (d a t.val) (Icc 0 1) a.val)
    (hCont : ∀ a : I, ContinuousOn (d a) (Ioc 0 T))
    (hBound : ∀ a : I, ∀ t ∈ Ioc 0 T, ‖d a t‖ ≤ M)
    (hGap : ∀ (a : I) t i, i ∈ ext →
      ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |Z a t i-Z a t j|) :
    let F (a : I) := shortRangeExteriorForcePath J ext N (Z a) (m a)
    let C := ⟨(2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖x-y‖+M,by positivity⟩
    LipschitzWith C F ∧
    ∃ ξ : I → ℝ → Fin n → ℝ,
      (∀ a, Measurable (ξ a) ∧ ContinuousOn (ξ a) (Ioc 0 T)) ∧
      (∀ a t i, i ∉ ext → ξ a t i = 0) ∧
      (∀ a, ∀ t ∈ Ioc 0 T, ‖ξ a t‖ ≤ C) ∧
      ∀ a, ∃ hI : IntervalIntegrable (ξ a) volume 0 T,
        HasDerivWithinAt (fun b : ℝ => dysonWindowSignalPrimitive hT.le (F (projIcc 0 1 zero_le_one b)))
          (dysonWindowIntegrableSignalPrimitive hT.le hI) (Icc 0 1) a.val := by
  intro F C
  have hLipZ := lipschitzWith_fullDysonWindowInterpolation_sup hT.le hZ hFull
  have hLipM := lipschitzWith_of_positiveTime_pathLabel_derivative_bound hT hPoint hBound
  have hSimple (a : I) (t : Icc (0:ℝ) T) : Function.Injective (Z a t) := by
    have h := (hFull a).2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT.le _ t.property] at h
    exact h.injective
  refine ⟨lipschitzWith_shortRangeExteriorForcePath J ext hN hδ hLipZ hLipM hSimple hGap,?_⟩
  exact exists_shortRangeExteriorPrimitive_derivative hT.le J ext hN hδ hZ hFull m d hPoint hCont hBound hGap

end LevyProbe
