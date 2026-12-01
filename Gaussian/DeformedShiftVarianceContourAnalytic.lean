module

public import Gaussian.DeformedShiftVarianceContourPointwise
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Joint holomorphy of the exact complex variance contour kernels. -/

@[expose] public section
noncomputable section

open Set Function
open scoped BigOperators Topology

namespace LevyProbe

/-- The first partial derivative of a jointly analytic scalar function
remains jointly analytic on an open set. -/
theorem analyticOnNhd_deriv_prod_first {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F S) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun z => F (z,p.2)) p.1) S := by
  let e : ℂ × ℂ := (1,0)
  let L := ContinuousLinearMap.apply ℂ ℂ e
  have he : AnalyticOnNhd ℂ (fun p => L (fderiv ℂ F p)) S :=
    (L.analyticOnNhd univ).comp hF.fderiv (mapsTo_univ _ _)
  apply he.congr hS
  intro p hp
  have hE : HasDerivAt (fun z : ℂ => (z,p.2)) e p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (((hF p hp).differentiableAt.hasFDerivAt).comp_hasDerivAt p.1 hE).deriv.symm

theorem analyticOnNhd_deriv_prod_second {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F S) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun w => F (p.1,w)) p.2) S := by
  let e : ℂ × ℂ := (0,1)
  let L := ContinuousLinearMap.apply ℂ ℂ e
  have he : AnalyticOnNhd ℂ (fun p => L (fderiv ℂ F p)) S :=
    (L.analyticOnNhd univ).comp hF.fderiv (mapsTo_univ _ _)
  apply he.congr hS
  intro p hp
  have hE : HasDerivAt (fun w : ℂ => (p.1,w)) e p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (((hF p hp).differentiableAt.hasFDerivAt).comp_hasDerivAt p.2 hE).deriv.symm

theorem analyticOnNhd_deformedShiftSubordinateProductTrace
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deformedShiftSubordinateProductTrace u t p.1 p.2) (S ×ˢ S) := by
  intro S
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hG (j : Fin n) : AnalyticOnNhd ℂ (fun z => deformedShiftSubordinatePole u t z j) S := by
    have hD : DifferentiableOn ℂ (fun z => deformedShiftSubordinatePole u t z j) S :=
      fun _ hz => (hasDerivAt_deformedShiftSubordinatePole hn u ht hz j).differentiableAt.differentiableWithinAt
    exact hD.analyticOnNhd hS
  unfold deformedShiftSubordinateProductTrace
  apply analyticOnNhd_const.mul
  apply Finset.analyticOnNhd_fun_sum
  intro j _
  exact ((hG j).comp analyticOnNhd_fst (fun (p : ℂ × ℂ) (hp : p ∈ S ×ˢ S) => hp.1)).mul
    ((hG j).comp analyticOnNhd_snd (fun (p : ℂ × ℂ) (hp : p ∈ S ×ˢ S) => hp.2))

theorem analyticOnNhd_deformedShiftFreeDividedDifference
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deformedShiftFreeDividedDifference u t p.1 p.2) (S ×ˢ S) := by
  intro S
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  let B (p : ℂ × ℂ) := deformedShiftSubordinateProductTrace u t p.1 p.2
  have hB : AnalyticOnNhd ℂ B (S ×ˢ S) := analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  have hQ : AnalyticOnNhd ℂ (fun p => 1-(t:ℂ)*B p) (S ×ˢ S) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul hB)
  have hD := hB.div hQ (fun p hp =>
    (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hp.1 hp.2).1)
  exact hD.congr (hS.prod hS) (fun p hp =>
    (deformedShiftFreeDividedDifference_eq_productTrace_div hn u ht hp.1 hp.2).2.symm)

/-- The two terms in the horizontal integration by parts and the literal
signed combination are jointly holomorphic, including equal parameters. -/
theorem differentiableOn_deformedShiftVarianceContourKernels
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftVarianceContourPrimitive u t p.1 p.2) (S ×ˢ S) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftVarianceContourCorrection u t p.1 p.2) (S ×ˢ S) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ => deformedShiftVarianceContourSigned u t p.1 p.2) (S ×ˢ S) := by
  intro S
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hO := hS.prod hS
  have hB := analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  have hD := analyticOnNhd_deformedShiftFreeDividedDifference hn u ht
  have hBz := analyticOnNhd_deriv_prod_first hO hB
  have hBzw := analyticOnNhd_deriv_prod_second hO hBz
  have hDw := analyticOnNhd_deriv_prod_second hO hD
  have hA : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (t:ℂ)^2*deformedShiftFreeDividedDifference u t p.1 p.2+t)
      (S ×ˢ S) := (analyticOnNhd_const.mul hD).add analyticOnNhd_const
  have hQ : AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ => deformedShiftVarianceContourCorrection u t p.1 p.2) (S ×ˢ S) :=
    (analyticOnNhd_const.mul hDw).mul hBz
  exact ⟨(hA.mul hBz).differentiableOn,hQ.differentiableOn,
    ((hA.mul hBzw).sub hQ).differentiableOn⟩

end LevyProbe
