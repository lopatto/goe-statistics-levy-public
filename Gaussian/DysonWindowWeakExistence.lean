module

public import Gaussian.DysonSolutionGraph
public import Gaussian.DysonWindowBrownianSignal
public import Gaussian.MatrixBrownianDysonSimpleStart

/-! Transporting weak matrix existence to any Gaussian compact-window driving signal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Rigidity Set Topology
open scoped NNReal Interval

namespace LevyProbe

/-- A collision-free integral solution supplies a point in the compact-window solution graph. -/
theorem exists_dysonWindowGraph_of_path {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x₀ : Fin n → ℝ} {signal x : ℝ → Fin n → ℝ} (hx₀ : x 0 = x₀)
    (hx : DysonPathOn T signal x) {B : DysonWindowPath n T}
    (hB : ∀ t : Icc (0:ℝ) T, B t = signal t.val) :
    ∃ X : DysonWindowPath n T, ((x₀,B),X) ∈ dysonWindowSolutionGraph n hT ∧
      ∀ t : Icc (0:ℝ) T, X t = x t.val := by
  let X : DysonWindowPath n T :=
    ⟨fun t => x t.val, continuousOn_iff_continuous_domRestrict.1 hx.continuousOn⟩
  have hX : EqOn (extendDysonWindowPath hT X) x (Icc 0 T) := fun _ ht =>
    extendDysonWindowPath_of_mem hT X ht
  have hB' : EqOn (extendDysonWindowPath hT B) signal (Icc 0 T) := fun t ht =>
    (extendDysonWindowPath_of_mem hT B ht).trans (hB ⟨t,ht⟩)
  have hx₀' := (hX (left_mem_Icc.2 hT)).trans hx₀
  refine ⟨X, ⟨hx₀',?_⟩,fun _ => rfl⟩
  refine ⟨(continuous_extendDysonWindowPath hT X).continuousOn, fun t ht => ?_, ?_⟩
  · rw [hX ht]
    exact hx.strictMono t ht
  · intro t ht i
    have hInt : (∫ v in (0:ℝ)..t, dysonRepulsion (extendDysonWindowPath hT X v) i) =
        ∫ v in (0:ℝ)..t, dysonRepulsion (x v) i := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ht.1] at hv
      exact congrArg (fun z => dysonRepulsion z i) (hX ⟨hv.1,hv.2.trans ht.2⟩)
    rw [hX ht, hX (left_mem_Icc.2 hT), hB' ht,hInt]
    exact hx.integral_eq t ht i

section Reference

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
  {x₀ : Fin n → ℝ} (hx₀ : StrictMono x₀)

include hB hInd hW₀ hW hC hCW hx₀

/-- `universalityperturbation2`: the measurable signal law of the simple-start matrix solution
agrees with the law of the given joint Gaussian signal on the compact window. The matrix
solution has the required deterministic initial data and supplies graph membership. -/
theorem exists_dysonWindowReference_of_gaussian_increments :
    ∃ D : Ω' → DysonWindowPath n (T:ℝ), Measurable D ∧ IdentDistrib C D P Q ∧
      ∀ᵐ ω ∂Q, ∃ Y : DysonWindowPath n (T:ℝ),
        ((x₀,D ω),Y) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T) ∧
        ∀ t : Icc (0:ℝ) (T:ℝ), Y t = matrixBrownianShiftedEigenvalues B (diagonalEntries x₀) 0 t.val ω := by
  let a := Real.sqrt (2/(n:ℝ))
  let M := diagonalEntries x₀
  have he : ascendingGOEEigenvalue M = x₀ := ascendingGOEEigenvalue_diagonalEntries hx₀.monotone
  have hMono : StrictMono (ascendingGOEEigenvalue M) := he.symm ▸ hx₀
  obtain ⟨V,hV,hVL,hVP⟩ := exists_matrixBrownianDysonPath_simpleStart hB hInd hMono
  have hVm (t : ℝ≥0) : AEMeasurable (V t) Q := aemeasurable_pi_iff.2 fun i => (hV i).aemeasurable t
  have hVc : ∀ᵐ ω ∂Q, Continuous (fun t => V t ω) := by
    filter_upwards [ae_all_iff.2 fun i => (hV i).cont] with ω hω
    exact continuous_pi hω
  have hV₀ : ∀ᵐ ω ∂Q, V 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i => (hV i).eval_zero_ae_eq_zero] with ω hω
    exact funext hω
  obtain ⟨D,hD,hDV⟩ := exists_measurable_dysonWindowSignal hVm hVc a T
  have hLaw := identDistrib_dysonWindowSignal_of_gaussian_increments hW₀ hV₀ hW hVL hC hD hCW hDV
  refine ⟨D,hD,hLaw,?_⟩
  filter_upwards [hDV,hVP] with ω hω hPath
  refine exists_dysonWindowGraph_of_path (NNReal.coe_nonneg T) (hPath.1.trans he) (hPath.2 T) ?_
  intro t
  simpa only [Pi.smul_def, smul_eq_mul] using hω t

/-- `universalityperturbation2`: for every deterministic strictly ordered start, a measurable
Gaussian driving signal has a collision-free solution on its compact time window almost surely. -/
theorem ae_dysonWindowSolvable_of_gaussian_increments :
    ∀ᵐ ω ∂P, (x₀, C ω) ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T) := by
  obtain ⟨D,hD,hLaw,hGraph⟩ := exists_dysonWindowReference_of_gaussian_increments
    hB hInd hW₀ hW hC hCW hx₀
  let S : Set (DysonWindowPath n (T:ℝ)) :=
    {f | (x₀,f) ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T)}
  have hS : MeasurableSet S := (measurableSet_dysonWindowSolvable n (NNReal.coe_nonneg T)).preimage
    (measurable_const.prodMk measurable_id)
  have hSolved : ∀ᵐ ω ∂Q, D ω ∈ S := hGraph.mono fun ω ⟨Y,hY,_⟩ =>
    ⟨((x₀,D ω),Y),hY,rfl⟩
  have hMap : ∀ᵐ f ∂Q.map D, f ∈ S := (ae_map_iff hD.aemeasurable hS).2 hSolved
  have hMap' : ∀ᵐ f ∂P.map C, f ∈ S := hLaw.map_eq.symm ▸ hMap
  exact ae_of_ae_map hC.aemeasurable hMap'

/-- `universalityperturbation2`: every measurable selection of the collision-free Dyson
solution on a standard Gaussian signal has the actual matrix spectral law at each fixed time,
from the diagonal matrix with the prescribed strictly ordered initial data. -/
theorem hasLaw_dysonWindowSolutionEval_of_gaussian_increments
    {S : (Fin n → ℝ) × DysonWindowPath n (T:ℝ) → DysonWindowPath n (T:ℝ)} (hS : Measurable S)
    (hSol : ∀ p ∈ Prod.fst '' dysonWindowSolutionGraph n (NNReal.coe_nonneg T),
      (p,S p) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T)) (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun ω => S (x₀,C ω) t)
      ((gaussianFrom (diagonalEntries x₀) t.val).map ascendingGOEEigenvalue) P := by
  obtain ⟨D,hD,hLaw,hGraph⟩ := exists_dysonWindowReference_of_gaussian_increments
    hB hInd hW₀ hW hC hCW hx₀
  let M := diagonalEntries x₀
  let eval (p : DysonWindowPath n (T:ℝ)) := S (x₀,p) t
  have hEval : Measurable eval := (ContinuousMap.measurable_eval t).comp
    (hS.comp (measurable_const.prodMk measurable_id))
  have hId := hLaw.comp hEval
  have hRef : eval ∘ D =ᵐ[Q] (fun ω => matrixBrownianShiftedEigenvalues B M 0 t.val ω) := by
    filter_upwards [hGraph] with ω hω
    obtain ⟨Y,hY,hYE⟩ := hω
    have hSGraph := hSol (x₀,D ω) ⟨((x₀,D ω),Y),hY,rfl⟩
    have hBoth := injOn_fst_dysonWindowSolutionGraph n (NNReal.coe_nonneg T) hSGraph hY rfl
    exact (congrArg (fun p => p.2 t) hBoth).trans (hYE t)
  have hM := hasLaw_realUpperEntries_matrixBrownian (fun ij => (hB ij).toIsPreBrownianReal)
    hInd M t.val.toNNReal
  have hSpec := (hasLaw_map (continuous_ascendingGOEEigenvalues n).measurable.aemeasurable).comp hM
  have hMlaw : HasLaw (fun ω => matrixBrownianShiftedEigenvalues B M 0 t.val ω)
      ((gaussianFrom M t.val).map ascendingGOEEigenvalue) Q := by
    simpa only [matrixBrownianShiftedEigenvalues,matrixBrownianShiftedUpper,zero_add,Function.comp_def,
      Real.coe_toNNReal _ t.property.1] using hSpec
  have hEvalLaw := hMlaw.congr hRef
  exact ⟨hId.aemeasurable_fst,hId.map_eq.trans hEvalLaw.map_eq⟩

end Reference

end LevyProbe
