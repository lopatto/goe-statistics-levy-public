module

public import Gaussian.DysonCouplingProduct
public import Gaussian.DysonWindowGOEEndpoint

/-! The common-signal coupling with an independent GOE start and all fixed interpolation labels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The two starts on the product space are the actual matrix start and the ordered spectrum
of the independently sampled GOE array. -/
def dysonGOEInterpolatedStart {n : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ) (α : ℝ)
    (p : Ω × UpperEntries n) : Fin n → ℝ :=
  dysonInterpolateInitial α (x₀ p.1) (ascendingGOEEigenvalue p.2)

/-- A single measurable selector produces every fixed-label collision-free path and identifies
its joint endpoint law with independent Gaussian noise from its random diagonal start. -/
structure DysonGOEWindowCoupling {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x₀ : Ω → Fin n → ℝ) {T : ℝ≥0} (C : Ω → DysonWindowPath n T)
    (S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T) : Prop where
  measurable_selector : Measurable S
  selects_solution : ∀ z ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T),
    (z,S z) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T)
  independent_starts_signal : IndepFun (fun p : Ω × UpperEntries n => (x₀ p.1,ascendingGOEEigenvalue p.2))
    (fun p => C p.1) (P.prod (goe n))
  solution : ∀ {α : ℝ}, α ∈ Icc 0 1 → ∀ᵐ p ∂(P.prod (goe n)),
    ((dysonGOEInterpolatedStart x₀ α p,C p.1),S (dysonGOEInterpolatedStart x₀ α p,C p.1)) ∈
      dysonWindowSolutionGraph n (NNReal.coe_nonneg T)
  endpoint_law : ∀ {α : ℝ}, α ∈ Icc 0 1 → ∀ t : Icc (0:ℝ) (T:ℝ),
    HasLaw (fun p : Ω × UpperEntries n =>
      (dysonGOEInterpolatedStart x₀ α p,S (dysonGOEInterpolatedStart x₀ α p,C p.1) t))
      ((((P.prod (goe n)).map (dysonGOEInterpolatedStart x₀ α)).prod (goe n)).map
        (fun p : (Fin n → ℝ) × UpperEntries n =>
          (p.1,ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2)))) (P.prod (goe n))
  goe_endpoint_law : ∀ t : Icc (0:ℝ) (T:ℝ),
    HasLaw (fun p : Ω × UpperEntries n => S (ascendingGOEEigenvalue p.2,C p.1) t)
      (((goe n).map ascendingGOEEigenvalue).map (fun y => dysonOUScale t.val • y)) (P.prod (goe n))

/-- LSY (3.1) and (3.6). Independently sample the comparison GOE start, use the same Brownian
signal for every fixed interpolation label, and recover the exact GOE law at that endpoint. -/
theorem exists_dysonGOEWindowCoupling {n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {B : Fin n × Fin n → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) Q) (hInd : iIndepFun (fun ij ω t => B ij t ω) Q)
    {W : ℝ≥0 → Ω → Fin n → ℝ} (hW₀ : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hW : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
      HasLaw (fun ω (j : Fin m) i => W (t (j.val+1)) ω i-W (t j.val) ω i)
        (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) P)
    {T : ℝ≥0} {C : Ω → DysonWindowPath n T} (hC : Measurable C)
    (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = Real.sqrt (2/(n:ℝ)) • W t.val.toNNReal ω)
    {x₀ : Ω → Fin n → ℝ} (hx₀ : AEMeasurable x₀ P) (hx : ∀ᵐ ω ∂P, StrictMono (x₀ ω))
    (hIC : IndepFun x₀ C P) :
    ∃ S, DysonGOEWindowCoupling P x₀ C S := by
  let ν := goe n
  let A := P.prod ν
  have hF : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) A P := measurePreserving_fst
  have hG : MeasurePreserving (Prod.snd : Ω × UpperEntries n → UpperEntries n) A ν := measurePreserving_snd
  let D (α : ℝ) := dysonGOEInterpolatedStart x₀ α
  let C' (p : Ω × UpperEntries n) := C p.1
  let W' (t : ℝ≥0) (p : Ω × UpperEntries n) := W t p.1
  have hW'₀ : ∀ᵐ p ∂A, W' 0 p = 0 := hF.quasiMeasurePreserving.ae hW₀
  have hW' (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
      HasLaw (fun p (j : Fin m) i => W' (t (j.val+1)) p i-W' (t j.val) p i)
        (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) A :=
    (hW t ht m).fun_comp hF.hasLaw
  have hC' : Measurable C' := hC.comp measurable_fst
  have hCW' : ∀ᵐ p ∂A, ∀ t : Icc (0:ℝ) (T:ℝ), C' p t = Real.sqrt (2/(n:ℝ)) • W' t.val.toNNReal p :=
    hF.quasiMeasurePreserving.ae hCW
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hPair : AEMeasurable (fun p : Ω × UpperEntries n => (x₀ p.1,ascendingGOEEigenvalue p.2)) A :=
    (hx₀.comp_quasiMeasurePreserving hF.quasiMeasurePreserving).prodMk (hEig.comp measurable_snd).aemeasurable
  have hD (α : ℝ) : AEMeasurable (D α) A :=
    (continuous_dysonInterpolateInitial α).measurable.comp_aemeasurable hPair
  have hStrict {α : ℝ} (hα : α ∈ Icc 0 1) : ∀ᵐ p ∂A, StrictMono (D α p) := by
    filter_upwards [hF.quasiMeasurePreserving.ae hx,
      hG.quasiMeasurePreserving.ae (goe_ae_strictMono_ascendingGOEEigenvalue n)] with p hp hq
    exact strictMono_dysonInterpolateInitial hα hp hq
  have hI := indepFun_prodStarts_signal hx₀ hEig.aemeasurable hC.aemeasurable hIC (Q:=ν)
  have hID (α : ℝ) : IndepFun (D α) C' A :=
    hI.comp (continuous_dysonInterpolateInitial α).measurable measurable_id
  obtain ⟨S,hS,hSol⟩ := exists_measurable_dysonWindowSolutionMap n (NNReal.coe_nonneg T)
  have hLaw {α : ℝ} (hα : α ∈ Icc 0 1) (t : Icc (0:ℝ) (T:ℝ)) :=
    hasLaw_dysonWindowSolutionEval_of_independent_start hB hInd hW'₀ hW' hC' hCW' (hD α)
      (hStrict hα) (hID α) hS hSol t
  refine ⟨S,⟨hS,hSol,hI,?_,hLaw,?_⟩⟩
  · intro α hα
    exact (ae_dysonWindowSolvable_of_independent_start hB hInd hW'₀ hW' hC' hCW' (hD α)
      (hStrict hα) (hID α)).mono fun p hp => hSol (D α p,C' p) hp
  · intro t
    have hAnchor : A.map (D 0) = ν.map ascendingGOEEigenvalue := by
      have H : HasLaw (fun p : Ω × UpperEntries n => ascendingGOEEigenvalue p.2)
          (ν.map ascendingGOEEigenvalue) A := (hasLaw_map hEig.aemeasurable).fun_comp hG.hasLaw
      change A.map (fun p : Ω × UpperEntries n =>
        dysonInterpolateInitial 0 (x₀ p.1) (ascendingGOEEigenvalue p.2)) = _
      simpa only [dysonInterpolateInitial_zero] using H.map_eq
    have h := hLaw (α:=0) (left_mem_Icc.2 zero_le_one)
      t
    let F (p : (Fin n → ℝ) × UpperEntries n) :=
      (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t.val • p.2))
    have hF' : Measurable F := by
      have hDiag : Measurable (diagonalEntries (n:=n)) := by
        apply Measurable.of_eval
        intro q
        unfold diagonalEntries
        split_ifs <;> fun_prop
      have hScale : Measurable (fun ξ : UpperEntries n => Real.sqrt t.val • ξ) := by
        apply Measurable.of_eval
        intro q
        exact (measurable_pi_apply q).const_mul _
      exact measurable_fst.prodMk (hEig.comp ((hDiag.comp measurable_fst).add (hScale.comp measurable_snd)))
    have hMarg := (hasLaw_map (measurable_snd :
      Measurable (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)).aemeasurable).comp h
    rw [hAnchor,Measure.map_map measurable_snd hF'] at hMarg
    change HasLaw (fun p : Ω × UpperEntries n =>
      S (dysonInterpolateInitial 0 (x₀ p.1) (ascendingGOEEigenvalue p.2),C p.1) t)
      (((ν.map ascendingGOEEigenvalue).prod (goe n)).map
        (fun p : (Fin n → ℝ) × UpperEntries n =>
          ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2))) A at hMarg
    rw [map_diagonalGaussianSpectrum_eq_gaussianMixture ν,
      gaussianMixture_goe_ascending_eq_scaled n t.property.1] at hMarg
    simpa only [dysonInterpolateInitial_zero] using hMarg

end LevyProbe
