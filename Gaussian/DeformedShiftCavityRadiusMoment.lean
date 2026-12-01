module

public import Gaussian.DeformedShiftCavityRadius
public import Gaussian.ShiftExpectationBounds

/-! Transfer the Cauchy estimate at a clipped radius to the true cavity
derivative square moment, with an explicit inverse-height bad-event cap. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- On the measured local-law event use the chosen Cauchy circle.
On its complement use the global bound for the physical derivative. -/
theorem integral_norm_sq_minorSquare_sub_freeDeriv_le_of_radius
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z.im ≠ 0) {K R : ℝ} (hK : 0 ≤ K)
    (hR : 0 < R) (hRadius : R ≤ |z.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
    let f := deriv (deformedFreeStieltjesComplex u t) z
    (∫ w, ‖S w-f‖^2 ∂μ) ≤ (2*K/((n : ℝ)*a*R))^2+(5/a^2)^2*μ.real Gᶜ := by
  intro μ a S f
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have ha := abs_pos.mpr hz
  have hn := Nat.zero_lt_of_lt i.isLt
  have hS := measurable_normalizedMinorResolventSquareTraceComplex i hz
  have hCap (w : UpperEntries n) : ‖S w-f‖ ≤ 5/a^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
      (norm_deriv_deformedFreeStieltjesComplex_le hn u ht hz)).trans_eq ?_)
    change a⁻¹^2+4/a^2=5/a^2
    ring
  exact integral_le_of_nonneg_of_good_event (μ := μ) ((hS.sub_const f).norm.pow_const 2)
    (fun _ => sq_nonneg _) hG (sq_nonneg _)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _)
      (norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le_of_radius u w i ht hz
        hK hR hRadius (hLocal w hw)) 2)
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (hCap w) 2)

end LevyProbe
