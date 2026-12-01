module

public import Gaussian.ShortRangeWindowComparison
public import Gaussian.ShortRangeLabelContinuation

/-! The LSY approximation bound holds for the whole continued label family. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval BigOperators

namespace LevyProbe

theorem continuous_dysonWindowCenteredByRate {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Type*} [TopologicalSpace A] {Z : A → DysonWindowPath n T}
    {m : A → C(Icc (0:ℝ) T,ℝ)} (hZ : Continuous Z) (hm : Continuous m) :
    Continuous (fun a => dysonWindowCenteredByRate hT (Z a) (m a)) := by
  unfold dysonWindowCenteredByRate dysonWindowCommonRate
  have hPack : Continuous (fun a => dysonWindowPack n T (fun _ => m a)) :=
    (dysonWindowPack n T).continuous.comp (continuous_pi fun _ => hm)
  exact hZ.add ((lipschitzWith_dysonWindowSignalPrimitive hT).continuous.comp hPack)

/-- The interior omitted-force estimate gives the norm bound for the exact residual path.
The exterior rates agree by the definition of the shortened dynamics. -/
theorem norm_shortRangeExteriorForcePath_sub_full_le {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t)) (m : C(Icc (0:ℝ) T,ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ t (i : Fin n), i ∉ ext →
      |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹+m t| ≤ C) :
    ‖shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J Finset.univ N Z m‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (pi_norm_le_iff_of_nonneg hC).2
  intro i
  rw [Real.norm_eq_abs,shortRangeExteriorForcePath_sub_full]
  by_cases hi : i ∈ ext
  · simpa only [ite_eq_left hi,abs_zero] using hC
  · rw [ite_eq_right hi,abs_neg,shortRangeExteriorForcePath_eval_of_simple J Finset.univ N hZ m,
      ite_eq_left (Finset.mem_univ i)]
    exact hBound t i hi

/-- LSY (3.48): Duhamel controls the path error on each ordered surviving label.
Continuity extends the uniform estimate to every label of the continued path family. -/
theorem norm_shortRangeContinuedWindow_sub_centered_le
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) (ext : Finset (Fin n))
    {Z X : I → DysonWindowPath n T} (hZ : Continuous Z) (hX : Continuous X)
    {m : I → C(Icc (0:ℝ) T,ℝ)} (hm : Continuous m)
    {d : I → Fin n → ℝ} {B : DysonWindowPath n T} {S : Set I}
    (hSafe : ∀ᵐ a : I, a ∈ S)
    (hFull : ∀ a ∈ S, ((d a,B),Z a) ∈ dysonWindowSolutionGraph n hT)
    (hShort : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J (n:ℝ)) (d a)
      (B+dysonWindowSignalPrimitive hT (shortRangeExteriorForcePath J ext (n:ℝ) (Z a) (m a))) (X a))
    (hOrd : ∀ a ∈ S, ∀ t, StrictMono (X a t))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ a ∈ S, ∀ t (i : Fin n), i ∉ ext →
      |(n:ℝ)⁻¹*∑ j ∈ Finset.univ \ J i, (Z a t i-Z a t j)⁻¹+m a t| ≤ C) :
    ∀ a : I, ‖X a-dysonWindowCenteredByRate hT (Z a) (m a)‖ ≤ T*C := by
  let H := {a : I | ‖X a-dysonWindowCenteredByRate hT (Z a) (m a)‖ ≤ T*C}
  have hClose : IsClosed H := isClosed_le
    (hX.sub (continuous_dysonWindowCenteredByRate hT hZ hm)).norm continuous_const
  have hH : ∀ᵐ a : I, a ∈ H := hSafe.mono fun a ha => by
    have hSimple (t : Icc (0:ℝ) T) : Function.Injective (Z a t) := by
      have h := (hFull a ha).2.strictMono t.val t.property
      rw [extendDysonWindowPath_of_mem hT _ t.property] at h
      exact h.injective
    have hErr := norm_shortRangeExteriorForcePath_sub_full_le J ext (n:ℝ) hSimple (m a) hC (hBound a ha)
    exact (norm_shortRangeWindow_sub_centered_le hT J hJ ext (hFull a ha) (m a)
      (hShort a ha) (hOrd a ha)).trans (mul_le_mul_of_nonneg_left hErr hT)
  let _ : (volume : Measure I).IsOpenPosMeasure := isOpenPosMeasure_unitInterval
  have hDense : Dense H := volume.dense_of_ae hH
  have hEq := hDense.closure_eq
  rw [hClose.closure_eq] at hEq
  intro a
  exact (hEq.symm ▸ mem_univ a : a ∈ H)

end LevyProbe
