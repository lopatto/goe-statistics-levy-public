module

public import Gaussian.DysonGOEWindowCoupling
public import Gaussian.MatrixBrownianShiftedDriverWindow
public import Gaussian.MatrixBrownianDysonEigenvaluePath

/-! The LSY common-driver coupling anchored at the actual positively smoothed matrix. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- LSY (3.1) and (3.6). On adjoining one independent GOE start to the original matrix
probability space, the actual perturbed matrix and the GOE comparison share one rank Brownian
signal. Every fixed interpolation label has a measurable collision-free solution with the
matrix Gaussian law. Label one is the actual original eigenvalue path. -/
theorem exists_matrixBrownianDysonGOEWindowCoupling {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) :
    let x₀ := matrixBrownianShiftedEigenvalues B x s 0
    ∃ (W : Fin n → ℝ≥0 → Ω → ℝ) (C : Ω → DysonWindowPath n T)
      (S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T),
      (∀ i, IsBrownianReal (W i) P) ∧
      (∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
        matrixBrownianRankEndpointProcess hB hInd x hs t ω i) =ᵐ[P] W i t) ∧
      Measurable C ∧
      (∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = Real.sqrt (2/(n:ℝ)) • (fun i => W i t.val.toNNReal ω)) ∧
      IndepFun (fun ω (v : Iic s) => TauCeti.Probability.matrixBrownian 1 n
        ((symmetricFill x).map Complex.ofReal) B v ω) C P ∧
      DysonGOEWindowCoupling P x₀ C S ∧
      ∀ᵐ p ∂(P.prod (goe n)), ∀ t : Icc (0:ℝ) (T:ℝ),
        S (dysonGOEInterpolatedStart x₀ 1 p,C p.1) t = matrixBrownianShiftedEigenvalues B x s t.val p.1 := by
  intro x₀
  obtain ⟨W,hW,hMod,hPath⟩ := exists_matrixBrownianShiftedDysonPath hB hInd x hs
  let V (t : ℝ≥0) (ω : Ω) (i : Fin n) := W i t ω
  have hVm (t : ℝ≥0) : AEMeasurable (V t) P := aemeasurable_pi_iff.2 fun i => (hW i).aemeasurable t
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [ae_all_iff.2 fun i => (hW i).cont] with ω hω
    exact continuous_pi hω
  have hW₀ : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 := ae_all_iff.2 fun i => (hW i).eval_zero_ae_eq_zero
  have hV₀ : ∀ᵐ ω ∂P, V 0 ω = 0 := hW₀.mono fun _ h => funext h
  obtain ⟨C,hC,hCW⟩ := exists_measurable_dysonWindowSignal hVm hVc (Real.sqrt (2/(n:ℝ))) T
  have hLaw := hasLaw_matrixBrownianRankContinuousDriver_standardIncrements hB hInd x hs hMod
  have hPast := indepFun_matrixBrownianPast_dysonWindowSignal hB hInd x hs hMod hW₀ hC hCW
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  let M (ω : Ω) := ascendingGOEEigenvalue (realUpperEntries
    (TauCeti.Probability.matrixBrownian 1 n ((symmetricFill x).map Complex.ofReal) B s ω))
  have hXeq : x₀ = M := by
    funext ω
    unfold x₀ M matrixBrownianShiftedEigenvalues matrixBrownianShiftedUpper
    rw [Real.toNNReal_zero,add_zero]
  have hXm : AEMeasurable x₀ P := by
    rw [hXeq]
    exact hEig.comp_aemeasurable
      (hasLaw_realUpperEntries_matrixBrownian (fun ij => (hB ij).toIsPreBrownianReal) hInd x s).aemeasurable
  have hXs : ∀ᵐ ω ∂P, StrictMono (x₀ ω) := hPath.mono fun ω h =>
    (h T).strictMono 0 (left_mem_Icc.2 (NNReal.coe_nonneg T))
  have hIC : IndepFun x₀ C P := by
    rw [hXeq]
    exact hPast.comp (hEig.comp (measurable_matrixBrownianPastUpper (n:=n) (t:=s))) measurable_id
  obtain ⟨S,hS⟩ := exists_dysonGOEWindowCoupling hB hInd hV₀ hLaw hC hCW hXm hXs hIC
  refine ⟨W,C,S,hW,hMod,hC,hCW,hPast,hS,?_⟩
  have hA : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  filter_upwards [hA.quasiMeasurePreserving.ae hPath,hA.quasiMeasurePreserving.ae hCW] with p pPath pC
  obtain ⟨X,hX,hEq⟩ := exists_dysonWindowGraph_of_path (NNReal.coe_nonneg T) rfl (pPath T) (by
    intro t
    simpa only [Pi.smul_def,smul_eq_mul] using pC t)
  have hY := hS.selects_solution (x₀ p.1,C p.1) ⟨((x₀ p.1,C p.1),X),hX,rfl⟩
  have hSame := injOn_fst_dysonWindowSolutionGraph n (NNReal.coe_nonneg T) hY hX rfl
  intro t
  rw [show dysonGOEInterpolatedStart x₀ 1 p = x₀ p.1 by
    unfold dysonGOEInterpolatedStart
    exact dysonInterpolateInitial_one _ _]
  exact (congrArg (fun q => q.2 t) hSame).trans (hEq t)

end LevyProbe
