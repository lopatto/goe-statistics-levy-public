module

public import Gaussian.ShortRangeExteriorPointwiseDerivative
public import Gaussian.AdditiveDriftWindowPrimitiveDerivative
public import Gaussian.DysonWindowFullDerivativeNorm
public import Gaussian.ShortRangeForcedWindowStability

/-! Differentiating the actual exterior driving primitive through time zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval

namespace LevyProbe

/-- The full label variation and bounded positive-time center slope determine the
exterior primitive derivative on the entire window. The resulting force is supported
on the exterior ranks and continuous on every positive-time subwindow. -/
theorem exists_shortRangeExteriorPrimitive_derivative
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) {N δ M : ℝ}
    (hN : 0 ≤ N) (hδ : 0 < δ)
    {x y : Fin n → ℝ} {B : DysonWindowPath n T} {Z : I → DysonWindowPath n T}
    (hZ : Continuous Z)
    (hFull : ∀ α, ((dysonInterpolateInitial α.val x y,B),Z α) ∈ dysonWindowSolutionGraph n hT)
    (m : I → C(Icc (0:ℝ) T,ℝ)) (d : I → ℝ → ℝ)
    (hPoint : ∀ α : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
      HasDerivWithinAt (fun β : ℝ => m (projIcc 0 1 zero_le_one β) t) (d α t.val) (Icc 0 1) α.val)
    (hCont : ∀ α : I, ContinuousOn (d α) (Ioc 0 T))
    (hBound : ∀ α : I, ∀ t ∈ Ioc 0 T, ‖d α t‖ ≤ M)
    (hGap : ∀ (α : I) t i, i ∈ ext →
      ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |Z α t i-Z α t j|) :
    let q := projIcc (0:ℝ) 1 zero_le_one
    let F (β : ℝ) := shortRangeExteriorForcePath J ext N (Z (q β)) (m (q β))
    let C := (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖x-y‖+M
    ∃ G : I → ℝ → Fin n → ℝ,
      (∀ α, Measurable (G α) ∧ ContinuousOn (G α) (Ioc 0 T)) ∧
      (∀ α t i, i ∉ ext → G α t i = 0) ∧
      (∀ α, ∀ t ∈ Ioc 0 T, ‖G α t‖ ≤ C) ∧
      ∀ α, ∃ hI : IntervalIntegrable (G α) volume 0 T,
        HasDerivWithinAt (fun β : ℝ => dysonWindowSignalPrimitive hT (F β))
          (dysonWindowIntegrableSignalPrimitive hT hI) (Icc 0 1) α.val := by
  intro q F C
  choose U hU hUbound using fun a => exists_fullDysonWindowInterpolation_pathDerivative_bounded hT hZ hFull a
  have hSimple (a : I) (t : Icc (0:ℝ) T) : Function.Injective (Z a t) := by
    have h := (hFull a).2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT _ t.property] at h
    exact h.injective
  let r (a : I) (t : ℝ) := extendDysonWindowPath hT (Z a) t
  let u (a : I) (t : ℝ) := extendDysonWindowPath hT (U a) t
  let K (i : Fin n) := Finset.univ \ J i
  let A (a : I) (t : ℝ) := shortRangeMaskedComparisonRate K N (r a t) (r a t)
  let g (a : I) (t : ℝ) (i : Fin n) := if i ∈ ext then shortRangeGenerator (A a t) (u a t) i+d a t else 0
  let G (a : I) := (Ioc (0:ℝ) T).piecewise (g a) (fun _ => 0)
  have hC (a : I) : ContinuousOn (g a) (Ioc 0 T) := by
    have hc := continuous_extendDysonWindowPath hT (Z a)
    have hR : Continuous (A a) := continuous_shortRangeMaskedComparisonRate K N hc hc
      (fun t => hSimple a (projIcc 0 T hT t)) (fun t => hSimple a (projIcc 0 T hT t))
    have hGen : Continuous (fun t => shortRangeGenerator (A a t) (u a t)) :=
      continuous_shortRangeGenerator.comp (hR.prodMk (continuous_extendDysonWindowPath hT (U a)))
    apply continuousOn_pi.2
    intro i
    by_cases hi : i ∈ ext
    · simp only [g,ite_eq_left hi]
      change ContinuousOn ((fun t => shortRangeGenerator (A a t) (u a t) i) + d a) (Ioc 0 T)
      exact ((continuous_apply i).comp hGen).continuousOn.add (hCont a)
    · simpa only [g,ite_eq_right hi] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioc 0 T))
  have hGc (a : I) : ContinuousOn (G a) (Ioc 0 T) :=
    (hC a).congr (fun t ht => piecewise_eq_of_mem _ _ _ ht)
  have hGm (a : I) : Measurable (G a) :=
    (hC a).measurable_piecewise continuousOn_const measurableSet_Ioc
  have hGz (a : I) (t : ℝ) (i : Fin n) (hi : i ∉ ext) : G a t i = 0 := by
    by_cases ht : t ∈ Ioc (0:ℝ) T
    · unfold G
      rw [piecewise_eq_of_mem _ _ _ ht]
      simp only [g,ite_eq_right hi]
    · unfold G
      rw [piecewise_eq_of_notMem _ _ _ ht]
      rfl
  have hGb (a : I) (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖G a t‖ ≤ C := by
    have ht' := Ioc_subset_Icc_self ht
    have h := norm_shortRangeExteriorPointwiseDerivative_le_of_omitted_gaps J ext hN hδ
      (Z a ⟨t,ht'⟩) (U a ⟨t,ht'⟩) (d a t) (hGap a ⟨t,ht'⟩)
    unfold G
    rw [piecewise_eq_of_mem _ _ _ ht]
    have hU₁ : ‖U a ⟨t,ht'⟩‖ ≤ ‖x-y‖ :=
      (ContinuousMap.norm_coe_le_norm (U a) ⟨t,ht'⟩).trans (hUbound a)
    have he : g a t = fun i => if i ∈ ext then shortRangeGenerator
      (shortRangeMaskedComparisonRate K N (Z a ⟨t,ht'⟩) (Z a ⟨t,ht'⟩)) (U a ⟨t,ht'⟩) i+d a t else 0 := by
      unfold g A r u
      rw [extendDysonWindowPath_of_mem hT _ ht',extendDysonWindowPath_of_mem hT _ ht']
    rw [he]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hU₁ (by positivity)) (hBound a t ht))
  have hD (a : I) (t : Icc (0:ℝ) T) (ht : 0 < t.val) :
      HasDerivWithinAt (fun β : ℝ => F β t) (G a t.val) (Icc 0 1) a.val := by
    have h := hasDerivWithinAt_shortRangeExteriorForcePath_eval J ext N a.property (hU a)
      (fun b _ => hSimple (q b)) t (hPoint a t ht)
    have hq : q a.val = a := projIcc_of_mem _ a.property
    have ht' : t.val ∈ Ioc (0:ℝ) T := ⟨ht,t.property.2⟩
    change HasDerivWithinAt (fun β : ℝ => F β t)
      (fun i => if i ∈ ext then shortRangeGenerator
        (shortRangeMaskedComparisonRate K N (Z (q a.val) t) (Z (q a.val) t)) (U a t) i+d a t.val
        else 0) (Icc 0 1) a.val at h
    rw [hq] at h
    unfold G
    rw [piecewise_eq_of_mem _ _ _ ht']
    unfold g A r u
    rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property]
    exact h
  refine ⟨G,fun a => ⟨hGm a,hGc a⟩,hGz,hGb,?_⟩
  intro a
  have hI₁ : IntegrableOn (G a) (Ioc 0 T) volume := by
    apply Integrable.of_bound (hGm a).aestronglyMeasurable C
    exact (ae_restrict_mem measurableSet_Ioc).mono (hGb a)
  have hI : IntervalIntegrable (G a) volume 0 T := ⟨hI₁,by
    rw [Ioc_eq_empty_of_le hT]
    exact integrableOn_empty⟩
  refine ⟨hI,?_⟩
  let W (b : ℝ) := G (q b)
  have hq (a : I) : q a.val = a := projIcc_of_mem _ a.property
  have hI' : IntervalIntegrable (W a.val) volume 0 T := by simpa only [W,hq] using hI
  have h := hasDerivWithinAt_dysonWindowSignalPrimitive_of_bounded_derivatives hT a.property
    (F:=F) (d:=W) hI'
    (fun b hb t ht => by
      have ht' := hD (q b) t ht
      rw [show (q b).val = b from congrArg Subtype.val (projIcc_of_mem _ hb)] at ht'
      exact ht')
    (fun b _ t ht => hGb (q b) t.val ⟨ht,t.property.2⟩)
  simpa only [W,hq] using h

end LevyProbe
