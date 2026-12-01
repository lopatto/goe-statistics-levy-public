module

public import Gaussian.DysonRankFilteredDriver
public import Gaussian.DysonWindowTimeTranslation

/-! Everywhere measurable fixed-time versions and observations of window prefixes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- The filtered driver may use globally measurable fixed-time representatives. Their
fixed-time equality is enough for the increment identities in deterministic meshes. -/
theorem exists_measurable_dysonRankProductDriver {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsBrownianReal (W i) P)
    (hMod : ∀ t i, (fun w => Real.sqrt ((n:ℝ)/2)*
      matrixBrownianRankEndpointProcess hB hInd x hs t w i) =ᵐ[P] W i t) :
    ∃ V : Fin n → ℝ≥0 → Ω → ℝ, (∀ i t, W i t =ᵐ[P] V i t) ∧
      (∀ i, IsFilteredPreBrownianReal (dysonRankProductFiltration P B x s)
        (fun t (p : Ω × UpperEntries n) => V i t p.1) (P.prod (goe n))) := by
  let h (i : Fin n) (t : ℝ≥0) : AEMeasurable (W i t) P := ((hW i).hasLaw_eval t).aemeasurable
  let V (i : Fin n) (t : ℝ≥0) := (h i t).mk (W i t)
  have he (i : Fin n) (t : ℝ≥0) : W i t =ᵐ[P] V i t := (h i t).ae_eq_mk
  have hV₀ (i : Fin n) : V i 0 =ᵐ[P] 0 := (he i 0).symm.trans (hW i).eval_zero_ae_eq_zero
  refine ⟨V,he,fun i => isFilteredPreBrownianReal_dysonRankProductDriver hB hInd x hs
    (fun j t => (h j t).measurable_mk) hV₀ (fun t j => (hMod t j).trans (he j t)) i⟩

/-- An adapted compact path prefix provides the adapted value of its endpoint-clamped extension. -/
theorem measurable_extendDysonWindowPath_of_adapted_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (X : Ω → DysonWindowPath n T)
    (hX : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w))) (u : ℝ≥0) :
    Measurable[ℱ u] (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (X w) u) := by
  let r := min u T
  have hr : r ≤ T := min_le_right _ _
  have hu : r ≤ u := min_le_left _ _
  let t : Icc (0:ℝ) (r:ℝ) := ⟨r,right_mem_Icc.2 (NNReal.coe_nonneg r)⟩
  have hMeas := (ContinuousMap.measurable_eval t).comp (hX r hr)
  have hExt (w : Ω) : extendDysonWindowPath (NNReal.coe_nonneg T) (X w) u =
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w) t := by
    change X w (projIcc 0 (T:ℝ) (NNReal.coe_nonneg T) (u:ℝ)) = X w ⟨r,_⟩
    congr 1
    apply Subtype.ext
    change (projIcc (0:ℝ) (T:ℝ) (NNReal.coe_nonneg T) u).val = r.val
    rw [coe_projIcc, max_eq_right (le_min (NNReal.coe_nonneg T) (NNReal.coe_nonneg u)),min_comm]
    rfl
  have hEq : (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (X w) u) =
      fun w => restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w) t := funext hExt
  rw [hEq]
  exact hMeas.mono (ℱ.mono hu) le_rfl

/-- Translation and prefix restriction commute. -/
theorem restrict_translateDysonWindowPath {n : ℕ} {q U T : ℝ} (hq : 0 ≤ q)
    (hqU : q ≤ U) (hUT : U ≤ T) (X : DysonWindowPath n T) :
    restrictDysonWindowPath (sub_le_sub_right hUT q) (translateDysonWindowPath hq (hqU.trans hUT) X) =
      translateDysonWindowPath hq hqU (restrictDysonWindowPath hUT X) := by
  apply ContinuousMap.ext
  intro t
  rfl

end LevyProbe
