module

public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.DysonCouplingProduct
public import Gaussian.DysonSolutionGraph

/-! Fourier factorization uses the deformed shift before the shared Brownian evolution.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

namespace DysonPaddedPairWindow

/-- The first starting matrix is independent of the native reference GOE
matrix and path, regardless of the law of the first start. -/
theorem indepFun_firstStart_nativeGOEInitialPath {n : ℕ}
    {L : Measure (UpperEntries (n+1))} [IsProbabilityMeasure L]
    {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow (L.prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts) :
    IndepFun (fun p => p.1.1) (fun p => (p.1.2,R.nativePath false p))
      ((L.prod (goe (n+1))).prod Q) := by
  let P := L.prod (goe (n+1))
  let μ := P.prod Q
  let b (z : DysonPaddedBrownianSamples n) := dysonPaddedWindowObserve (dysonPaddedRank (center false)) (R.signal z)
  have hb : Measurable b :=
    (dysonPaddedWindowObserve (dysonPaddedRank (center false))).continuous.measurable.comp R.signal_measurable
  obtain ⟨S,hS,hSol⟩ := exists_measurable_dysonWindowSolutionMap (n+1) (NNReal.coe_nonneg T)
  let U : UpperEntries (n+1) × DysonPaddedBrownianSamples n → UpperEntries (n+1) × DysonWindowPath (n+1) T :=
    fun p => (p.1,S (ascendingGOEEigenvalue p.1,b p.2))
  have hEig := (continuous_ascendingGOEEigenvalues (n+1)).measurable
  have hU : Measurable U := measurable_fst.prodMk (hS.comp ((hEig.comp measurable_fst).prodMk (hb.comp measurable_snd)))
  have hI₀ : IndepFun (fun p : UpperEntries (n+1) × UpperEntries (n+1) => p.1) (fun p => p.2) P :=
    indepFun_prod measurable_id measurable_id
  have hI : IndepFun (fun p => p.1.1) (fun p => (p.1.2,p.2)) μ :=
    (indepFun_prodStarts_signal (Q:=Q) measurable_snd.aemeasurable measurable_id.aemeasurable
      measurable_fst.aemeasurable hI₀.symm).symm
  have hFormer : IndepFun (fun p => p.1.1) (fun p => U (p.1.2,p.2)) μ :=
    hI.comp measurable_id hU
  apply hFormer.congr EventuallyEq.rfl
  filter_upwards [(R.native_selection false).graph] with p hp
  let q := (ascendingGOEEigenvalue p.1.2,b p.2)
  have hq : (q,R.nativePath false p) ∈ dysonWindowSolutionGraph (n+1) (NNReal.coe_nonneg T) := hp
  have hSq := hSol q ⟨(q,R.nativePath false p),hq,rfl⟩
  have hSame : (q,S q) = (q,R.nativePath false p) :=
    injOn_fst_dysonWindowSolutionGraph (n+1) (NNReal.coe_nonneg T) hSq hq rfl
  have hPath : S q = R.nativePath false p := congrArg Prod.snd hSame
  change (p.1.2,S q) = (p.1.2,R.nativePath false p)
  exact Prod.ext rfl hPath

/-- The deformed initial matrix is independent of the joint GOE initial
matrix and entire native GOE path on the actual Appendix C carrier.
The uniqueness of the native solution identifies the correct measurable
function of the GOE seed and the future common Brownian sample. -/
theorem indepFun_deformedStart_nativeGOEInitialPath {n : ℕ}
    (u : UpperEntries (n+1)) (s : ℝ) {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow ((gaussianFrom u s).prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts) :
    IndepFun (fun p => p.1.1) (fun p => (p.1.2,R.nativePath false p))
      (((gaussianFrom u s).prod (goe (n+1))).prod Q) :=
  R.indepFun_firstStart_nativeGOEInitialPath

/-- Measurable shifts of the independent first and reference starts retain
independence of the first shift from the reference shift and endpoint. -/
theorem indepFun_firstShift_GOEShift_nativeEndpoint {n : ℕ}
    {L : Measure (UpperEntries (n+1))} [IsProbabilityMeasure L]
    {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow (L.prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (ζx ζy : UpperEntries (n+1) → ℝ) (hx : Measurable ζx) (hy : Measurable ζy)
    (t : Icc (0:ℝ) (T:ℝ)) :
    IndepFun (fun p => ζx p.1.1) (fun p => (ζy p.1.2,R.nativePath false p t))
      ((L.prod (goe (n+1))).prod Q) := by
  let f (p : UpperEntries (n+1) × DysonWindowPath (n+1) T) := (ζy p.1,p.2 t)
  have hf : Measurable f := (hy.comp measurable_fst).prodMk
    ((continuous_eval_const t).measurable.comp measurable_snd)
  exact R.indepFun_firstStart_nativeGOEInitialPath.comp hx hf

/-- The literal independence used in the Fourier representation, for the
native deformed shift and the pair of native GOE shift and GOE endpoint. -/
theorem indepFun_deformedShift_GOEShift_nativeEndpoint {n : ℕ}
    (u : UpperEntries (n+1)) (s : ℝ) {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow ((gaussianFrom u s).prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (ζx ζy : UpperEntries (n+1) → ℝ) (hx : Measurable ζx) (hy : Measurable ζy)
    (t : Icc (0:ℝ) (T:ℝ)) :
    IndepFun (fun p => ζx p.1.1) (fun p => (ζy p.1.2,R.nativePath false p t))
      (((gaussianFrom u s).prod (goe (n+1))).prod Q) :=
  R.indepFun_firstShift_GOEShift_nativeEndpoint ζx ζy hx hy t

end DysonPaddedPairWindow

end LevyProbe
