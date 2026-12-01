module

public import Limiting.AngularWeightedSpace
public import Limiting.AngularWeightedAverage
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pointwise identities of weighted profiles lift to Bochner conditional expectations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set

namespace LevyProbe

private def angularWeightedCenterEval : AngularProfilePair →L[ℂ] ℂ :=
  angularProfileDerivativeEval ⟨1 / 2, by norm_num, by norm_num⟩

private theorem ae_condExp_map_eq_zero {Ω E F : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {μ : Measure Ω} {f : Ω → E} (hf : Integrable f μ)
    (L : E →L[ℝ] F) (hL : ∀ᵐ x ∂μ, L (f x) = 0) :
    ∀ᵐ x ∂μ, L (μ[f | m] x) = 0 := by
  have hCom := L.comp_condExp_comm (m := m) hf
  have hZero : μ[L ∘ f | m] =ᵐ[μ] μ[(0 : Ω → F) | m] :=
    condExp_congr_ae hL
  rw [condExp_zero] at hZero
  exact hCom.trans hZero

/-- A Bochner integral of compatible weighted profiles again belongs to the closed graph. -/
theorem integral_mem_angularWeightedGraphSpace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → AngularProfilePair} (hf : Integrable f μ)
    {r : ℝ} (hr : r < 1) (h : ∀ᵐ x ∂μ, f x ∈ angularWeightedGraphSpace hr) :
    (∫ x, f x ∂μ) ∈ angularWeightedGraphSpace hr := by
  let R := (angularWeightedCompatibilityResidual hr).restrictScalars ℝ
  let C := angularWeightedCenterEval.restrictScalars ℝ
  have hR : ∀ᵐ x ∂μ, R (f x) = 0 := h.mono fun x hx => hx.1
  have hC : ∀ᵐ x ∂μ, C (f x) = 0 := h.mono fun x hx => hx.2
  have hR' : R (∫ x, f x ∂μ) = 0 := by
    rw [← R.integral_comp_comm hf, integral_congr_ae hR, integral_zero]
  have hC' : C (∫ x, f x ∂μ) = 0 := by
    rw [← C.integral_comp_comm hf, integral_congr_ae hC, integral_zero]
  exact ⟨hR', hC'⟩

/-- Conditional expectation preserves the closed reconstruction graph. -/
theorem ae_condExp_mem_angularWeightedGraphSpace {Ω : Type*} [MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → AngularProfilePair} (hf : Integrable f μ)
    {r : ℝ} (hr : r < 1) (h : ∀ᵐ x ∂μ, f x ∈ angularWeightedGraphSpace hr) :
    ∀ᵐ x ∂μ, μ[f | m] x ∈ angularWeightedGraphSpace hr := by
  let R := (angularWeightedCompatibilityResidual hr).restrictScalars ℝ
  let C := angularWeightedCenterEval.restrictScalars ℝ
  have hR : ∀ᵐ x ∂μ, R (f x) = 0 := h.mono fun x hx => hx.1
  have hC : ∀ᵐ x ∂μ, C (f x) = 0 := h.mono fun x hx => hx.2
  filter_upwards [ae_condExp_map_eq_zero (m := m) hf R hR,
    ae_condExp_map_eq_zero (m := m) hf C hC] with x hRx hCx
  exact ⟨hRx, hCx⟩

/-- A pointwise almost-everywhere identity on the angular segment is an almost-everywhere
identity of compatible weighted profiles. -/
theorem ae_eq_angularProfiles_of_valueEval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → AngularProfilePair} {r : ℝ} (hr : r < 1)
    (hf : ∀ᵐ x ∂μ, f x ∈ angularWeightedGraphSpace hr)
    (hg : ∀ᵐ x ∂μ, g x ∈ angularWeightedGraphSpace hr)
    (hEval : ∀ a : AngularSegment,
      (fun x => angularProfileValueEval a (f x)) =ᵐ[μ] (fun x => angularProfileValueEval a (g x))) :
    f =ᵐ[μ] g := by
  obtain ⟨S, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense AngularSegment
  let : Countable (↥S) := hCount.to_subtype
  have hAE : ∀ᵐ x ∂μ, ∀ a : S, angularProfileValueEval a.val (f x) = angularProfileValueEval a.val (g x) :=
    ae_all_iff.2 fun a => hEval a.val
  filter_upwards [hf, hg, hAE] with x hFx hGx hV
  have hEq : EqOn (f x).1 (g x).1 S := fun a ha => hV ⟨a, ha⟩
  have hCl := hEq.closure (f x).1.continuous (g x).1.continuous
  rw [hDense.closure_eq] at hCl
  have hVal : (f x).1 = (g x).1 := ContinuousMap.ext fun a => hCl (Set.mem_univ a)
  exact AngularProfileCompatible.ext_value ((mem_angularWeightedGraphSpace_iff hr _).1 hFx).1
    ((mem_angularWeightedGraphSpace_iff hr _).1 hGx).1 hVal

/-- The scalar conditional identities at every direction determine the full weighted
conditional expectations, using a countable dense set and reconstruction. -/
theorem condExp_angularProfiles_eq_of_valueEval {Ω : Type*} [MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → AngularProfilePair} {r : ℝ} (hr : r < 1)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hF : ∀ᵐ x ∂μ, f x ∈ angularWeightedGraphSpace hr)
    (hG : ∀ᵐ x ∂μ, g x ∈ angularWeightedGraphSpace hr)
    (hEval : ∀ a : AngularSegment,
      μ[(fun x => angularProfileValueEval a (f x)) | m] =ᵐ[μ]
        μ[(fun x => angularProfileValueEval a (g x)) | m]) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  refine ae_eq_angularProfiles_of_valueEval hr (ae_condExp_mem_angularWeightedGraphSpace hf hr hF)
    (ae_condExp_mem_angularWeightedGraphSpace hg hr hG) ?_
  intro a
  let L := (angularProfileValueEval a).restrictScalars ℝ
  exact (L.comp_condExp_comm (m := m) hf).trans ((hEval a).trans (L.comp_condExp_comm (m := m) hg).symm)

end LevyProbe
