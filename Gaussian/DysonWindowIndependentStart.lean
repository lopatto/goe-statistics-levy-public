module

public import Gaussian.DysonWindowWeakExistence
import Mathlib.MeasureTheory.Measure.Prod

/-! Common-signal solutions from independent random starts and their exact joint endpoint laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Rigidity Set
open scoped NNReal ENNReal

namespace LevyProbe

section IndependentStart

variable {n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {B : Fin n × Fin n → ℝ≥0 → Ω' → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) Q)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) Q)
  {W : ℝ≥0 → Ω → Fin n → ℝ} (hW₀ : ∀ᵐ ω ∂P, W 0 ω = 0)
  (hW : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
    HasLaw (fun ω (j : Fin m) i => W (t (j.val+1)) ω i-W (t j.val) ω i)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) P)
  {T : ℝ≥0} {C : Ω → DysonWindowPath n (T:ℝ)} (hC : Measurable C)
  (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = Real.sqrt (2/(n:ℝ)) • W t.val.toNNReal ω)
  {D : Ω → Fin n → ℝ} (hD : AEMeasurable D P) (hStrict : ∀ᵐ ω ∂P, StrictMono (D ω))
  (hIC : IndepFun D C P)

include hB hInd hW₀ hW hC hCW hD hStrict hIC

/-- `universalityperturbation2`: the same Gaussian signal admits a collision-free Dyson
solution for every almost surely ordered random start independent of its continuous path. -/
theorem ae_dysonWindowSolvable_of_independent_start :
    ∀ᵐ ω ∂P, (D ω,C ω) ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T) := by
  let S := Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T)
  have hS : MeasurableSet S := measurableSet_dysonWindowSolvable n (NNReal.coe_nonneg T)
  let μ := P.map D
  let ν := P.map C
  have hθ : ∀ᵐ z ∂μ, StrictMono z := (ae_map_iff hD (isOpen_chamber n).measurableSet).2 hStrict
  have hSec : ∀ᵐ z ∂μ, ∀ᵐ c ∂ν, (z,c) ∈ S := hθ.mono fun z hz =>
    (ae_map_iff hC.aemeasurable (hS.preimage (measurable_const.prodMk measurable_id))).2
      (ae_dysonWindowSolvable_of_gaussian_increments hB hInd hW₀ hW hC hCW hz)
  have hGood := (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 hSec
  exact (hIC.hasLaw_prod (hasLaw_map hD) (hasLaw_map hC.aemeasurable)).ae hGood

/-- `universalityperturbation2`: the selected common-signal solution and its independent initial
data have the actual joint Gaussian matrix endpoint law at every deterministic time.
The comparison matrix is diagonal with the initial data and receives an independent GOE. -/
theorem hasLaw_dysonWindowSolutionEval_of_independent_start
    {S : (Fin n → ℝ) × DysonWindowPath n (T:ℝ) → DysonWindowPath n (T:ℝ)} (hS : Measurable S)
    (hSol : ∀ p ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T),
      (p,S p) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T)) (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun ω => (D ω,S (D ω,C ω) t))
      (((P.map D).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2)))) P := by
  let μ := P.map D
  let ν := P.map C
  let A (p : (Fin n → ℝ) × DysonWindowPath n (T:ℝ)) := (p.1,S p t)
  let K (p : (Fin n → ℝ) × UpperEntries n) :=
    (p.1,ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2))
  have hA : Measurable A := measurable_fst.prodMk ((ContinuousMap.measurable_eval t).comp hS)
  have hEig : Measurable (ascendingGOEEigenvalue (n:=n)) := (continuous_ascendingGOEEigenvalues n).measurable
  have hDiag : Measurable (diagonalEntries (n:=n)) := by
    apply Measurable.of_eval
    intro q
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hScale : Measurable (fun ξ : UpperEntries n => Real.sqrt t.val • ξ) := by
    apply Measurable.of_eval
    intro q
    exact (measurable_pi_apply q).const_mul _
  have hK : Measurable K := measurable_fst.prodMk (hEig.comp
    ((hDiag.comp measurable_fst).add (hScale.comp measurable_snd)))
  have hPair : HasLaw (fun ω => (D ω,C ω)) (μ.prod ν) P :=
    hIC.hasLaw_prod (hasLaw_map hD) (hasLaw_map hC.aemeasurable)
  have hθ : ∀ᵐ z ∂μ, StrictMono z := (ae_map_iff hD (isOpen_chamber n).measurableSet).2 hStrict
  have hEval (z : Fin n → ℝ) (hz : StrictMono z) :
      ν.map (fun c : DysonWindowPath n (T:ℝ) => S (z,c) t) =
        (goe n).map (fun ξ : UpperEntries n => ascendingGOEEigenvalue
          (diagonalEntries z + Real.sqrt t.val • ξ)) := by
    let F (c : DysonWindowPath n (T:ℝ)) := S (z,c) t
    let M (ξ : UpperEntries n) := diagonalEntries z + Real.sqrt t.val • ξ
    have hF : Measurable F := (ContinuousMap.measurable_eval t).comp
      (hS.comp (measurable_const.prodMk measurable_id))
    have hM : Measurable M := measurable_const.add hScale
    calc
      _ = P.map (F ∘ C) := Measure.map_map hF hC
      _ = (gaussianFrom (diagonalEntries z) t.val).map ascendingGOEEigenvalue :=
        (hasLaw_dysonWindowSolutionEval_of_gaussian_increments hB hInd hW₀ hW hC hCW hz hS hSol t).map_eq
      _ = _ := by
        change ((goe n).map M).map ascendingGOEEigenvalue = _
        rw [Measure.map_map hEig hM]
        rfl
  have hMap : (μ.prod ν).map A = (μ.prod (goe n)).map K := by
    apply Measure.ext_prod
    intro L R hL hR
    have hLA : MeasurableSet (A ⁻¹' (L ×ˢ R)) := (hL.prod hR).preimage hA
    have hLK : MeasurableSet (K ⁻¹' (L ×ˢ R)) := (hL.prod hR).preimage hK
    rw [Measure.map_apply hA (hL.prod hR), Measure.map_apply hK (hL.prod hR),
      Measure.prod_apply hLA, Measure.prod_apply hLK]
    apply lintegral_congr_ae
    filter_upwards [hθ] with z hStrict
    by_cases hz : z ∈ L
    · have hOne : Prod.mk z ⁻¹' (A ⁻¹' (L ×ˢ R)) = (fun c => S (z,c) t) ⁻¹' R := by
        ext c
        simp [A, hz]
      have hTwo : Prod.mk z ⁻¹' (K ⁻¹' (L ×ˢ R)) = (fun ξ =>
          ascendingGOEEigenvalue (diagonalEntries z+Real.sqrt t.val • ξ)) ⁻¹' R := by
        ext ξ
        simp [K,hz]
      have hF : Measurable (fun c : DysonWindowPath n (T:ℝ) => S (z,c) t) :=
        (hA.comp measurable_prodMk_left).snd
      have hG : Measurable (fun ξ : UpperEntries n => ascendingGOEEigenvalue
          (diagonalEntries z+Real.sqrt t.val • ξ)) := (hK.comp measurable_prodMk_left).snd
      rw [hOne,hTwo,← Measure.map_apply hF hR,← Measure.map_apply hG hR,hEval z hStrict]
    · have hOne : Prod.mk z ⁻¹' (A ⁻¹' (L ×ˢ R)) = ∅ := by
        ext c
        simp [A,hz]
      have hTwo : Prod.mk z ⁻¹' (K ⁻¹' (L ×ˢ R)) = ∅ := by
        ext ξ
        simp [K,hz]
      rw [hOne,hTwo,measure_empty,measure_empty]
  have h := (hasLaw_map hA.aemeasurable).comp hPair
  exact ⟨h.aemeasurable,h.map_eq.trans hMap⟩

end IndependentStart

end LevyProbe
