module

public import Gaussian.DeformedShiftCavityRadiusMoment
import Gaussian.GOEConditioning

/-! The cavity-square mean remains quantitative when the Cauchy disk
is clipped by the horizontal native bulk interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A measured local law on the chosen clipped Cauchy radius controls
the expected square-trace deviation at the corresponding derivative scale. -/
theorem integral_norm_minorSquare_sub_freeDeriv_le_of_radius
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {K R : ℝ} (hK : 0 ≤ K)
    (hR : 0 < R) (hRadius : R ≤ |z.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    (∫ w, ‖normalizedMinorResolventSquareTraceComplex w i z-
      deriv (deformedFreeStieltjesComplex u t) z‖ ∂gaussianFrom u t) ≤
      2*K/((n : ℝ)*|z.im| * R)+(5/|z.im|^2)*(gaussianFrom u t).real Gᶜ := by
  let μ := gaussianFrom u t
  let a := |z.im|
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let f := deriv (deformedFreeStieltjesComplex u t) z
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hn := Nat.zero_lt_of_lt i.isLt
  have hS := measurable_normalizedMinorResolventSquareTraceComplex i hz
  have hCap (w : UpperEntries n) : ‖S w-f‖ ≤ 5/a^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
      (norm_deriv_deformedFreeStieltjesComplex_le hn u ht hz)).trans_eq ?_)
    change a⁻¹^2+4/a^2=5/a^2
    ring
  exact integral_le_of_nonneg_of_good_event (μ := μ) (hS.sub_const f).norm
    (fun _ => norm_nonneg _) hG (by positivity)
    (fun w hw => norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le_of_radius
      u w i ht hz hK hR hRadius (hLocal w hw)) hCap

end LevyProbe
