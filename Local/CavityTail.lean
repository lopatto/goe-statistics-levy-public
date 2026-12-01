module

public import Local.CavityProduct

/-! The fixed-minor cavity bound averaged over the independently sampled minor. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- `sitisi`: the ordered off-diagonal term in the single-site Schur complement. -/
def offDiagonalCavity {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ)
    (f : ℝ → ℝ) : ℂ :=
  offDiagonalQuadratic (minorResolvent x i E η) (fun j => f (symmetricFill x i j))

theorem measurable_minorResolvent_apply {n : ℕ} (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperEntries n => minorResolvent x i E η j k) := by
  have heq : (fun x : UpperEntries n => minorResolvent x i E η j k) =
      (fun x : UpperEntries n => resolventEntry (zeroSites x {i}) j k E η) :=
    funext fun x => minorResolvent_apply_eq_padded x i j k E η hη
  rw [heq]
  have hR : Measurable (fun y : UpperEntries n => resolventEntry y j.val k.val E η) :=
    (continuous_resolventEntry j.val k.val E η hη).measurable
  have hzero : Measurable (fun y : UpperEntries n => zeroSites y {i}) :=
    measurable_zeroSites {i}
  exact hR.comp hzero

theorem measurable_offDiagonalQuadratic_comp {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (a : Ω → ι → ι → ℂ) (row : Ω → ι → ℝ)
    (ha : ∀ j k, Measurable fun ω => a ω j k)
    (hrow : ∀ j, Measurable fun ω => row ω j) :
    Measurable (fun ω => offDiagonalQuadratic (a ω) (row ω)) := by
  unfold offDiagonalQuadratic
  fun_prop

private theorem measureReal_prod_le_of_sections {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure A) (M : Measure B) [IsProbabilityMeasure P]
    [IsProbabilityMeasure M] {S : Set (A × B)} (hS : MeasurableSet S) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ y, P.real ((fun x => (x,y)) ⁻¹' S) ≤ C) : (P.prod M).real S ≤ C := by
  change ((P.prod M) S).toReal ≤ C
  have hInt : (P.prod M) S ≤ ENNReal.ofReal C := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ _ : B, ENNReal.ofReal C ∂M := lintegral_mono fun y => by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P ((fun x => (x,y)) ⁻¹' S))]
        exact ENNReal.ofReal_le_ofReal (h y)
      _ = _ := by simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hInt).trans_eq (ENNReal.toReal_ofReal hC)

/-- `tiestimateprobability2`: the finite-`n` Markov bound with the actual iid
row and minor, for any measurable coordinatewise truncation with a centered,
bounded-variance output law. -/
theorem measureReal_offDiagonalCavity_tail_of_map {n : ℕ} (i : Fin n)
    (E η : ℝ) (hη : 0 < η) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) {V d : ℝ} (hV : 0 ≤ V) (hd : 0 < d)
    (h₀ : ∫ y : ℝ, y ∂(μ.map f) = 0)
    (h₁ : Integrable (fun y : ℝ => y) (μ.map f))
    (h₂ : Integrable (fun y : ℝ => y^2) (μ.map f))
    (h₂V : (∫ y : ℝ, y^2 ∂(μ.map f)) ≤ V) :
    (Measure.pi fun _ : UpperIndex n => μ).real {x | d ≤ ‖offDiagonalCavity x i E η f‖} ≤
      (2 * V^2 * ((n : ℝ) / η^2)) / d^2 := by
  let J := {j : Fin n // j ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  let P := Measure.pi fun _ : J => μ.map f
  let Q := Measure.pi fun _ : M => μ
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let frow (row : J → ℝ) (j : J) := f (row j)
  have hfrow : Measurable frow := Measurable.of_eval fun j => hf.comp (measurable_pi_apply j)
  have hmpRow : MeasurePreserving frow (Measure.pi fun _ : J => μ) P :=
    ⟨hfrow, Measure.pi_map_pi fun _ => hf.aemeasurable⟩
  let unpack := Prod.map frow (id : (M → ℝ) → (M → ℝ)) ∘ cavitySplit i
  have hMap : MeasurePreserving unpack (Measure.pi fun _ : UpperIndex n => μ) (P.prod Q) :=
    (hmpRow.prod (MeasurePreserving.id Q)).comp (measurePreserving_cavitySplit i μ)
  let F (p : (J → ℝ) × (M → ℝ)) : ℂ :=
    offDiagonalQuadratic (minorResolvent (paddedCavityMinor i p.2) i E η) p.1
  let S : Set ((J → ℝ) × (M → ℝ)) := {p | d ≤ ‖F p‖}
  have hF : Measurable F := measurable_offDiagonalQuadratic_comp _ _
    (fun j k => (measurable_minorResolvent_apply i j k E η hη.ne').comp
      ((measurable_paddedCavityMinor i).comp measurable_snd))
    (fun j => (measurable_pi_apply j).comp measurable_fst)
  have hS : MeasurableSet S := measurableSet_le measurable_const hF.norm
  have hEq : {x | d ≤ ‖offDiagonalCavity x i E η f‖} = unpack ⁻¹' S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, unpack, Function.comp_apply, F, S,
      Prod.map_fst, Prod.map_snd, id_eq, frow, minorResolvent_paddedCavityMinor_cavitySplit]
    rfl
  rw [hEq, ← map_measureReal_apply hMap.measurable hS, hMap.map_eq]
  refine measureReal_prod_le_of_sections P Q hS (by positivity) (fun m => ?_)
  exact measureReal_offDiagonalQuadratic_minor_tail (paddedCavityMinor i m) i E η hη
    (fun _ => μ.map f) hV hd (fun _ => h₀) (fun _ => h₁) (fun _ => h₂) (fun _ => h₂V)

end LevyProbe
