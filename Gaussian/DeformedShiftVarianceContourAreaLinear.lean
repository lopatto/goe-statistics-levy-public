module

public import Gaussian.DeformedShiftVarianceContourAreaTrace

/-! Fubini and linearity with the finite explicit endpoints of the
deformed variance contour. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

/-- The contribution at a fixed real endpoint of the horizontal
integration by parts. -/
def deformedShiftVarianceContourAreaEndpoint (f g χ : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (e r h : ℝ) (K : ℂ → ℂ → ℂ) : ℂ :=
  ∫ p in D, helfferDbarTwice f χ p.1 p.2*(∫ y in Icc r h, helfferDbarTwice g χ e y*
    K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ((e:ℂ)+(y:ℂ)*Complex.I))

theorem integrableOn_integral_prod_of_continuousOn_compact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)]
    {D : Set (ℝ × ℝ)} {V : Set X} (hD : IsCompact D) (hV : IsCompact V)
    {F : (ℝ × ℝ) × X → ℂ} (hF : ContinuousOn F (D ×ˢ V)) :
    IntegrableOn (fun p => ∫ y in V, F (p,y)) D := by
  have hI : Integrable F (((volume : Measure (ℝ × ℝ)).restrict D).prod ((volume : Measure X).restrict V)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hF.integrableOn_compact (hD.prod hV)
  exact MeasureTheory.Integrable.integral_prod_left hI

theorem integrableOn_deformedShiftVarianceContourAreaPair_integrand
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {D D' : Set (ℝ × ℝ)} (hD : IsCompact D) (hD' : IsCompact D')
    {K : ℂ → ℂ → ℂ}
    (hK : let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
      ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K (z p.1) (z p.2)) (D ×ˢ D')) :
    IntegrableOn (fun p => helfferDbarTwice f χ p.1 p.2*
      (∫ q in D', helfferDbarTwice g χ q.1 q.2*
        K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ((q.1:ℂ)+(q.2:ℂ)*Complex.I))) D := by
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice g χ)
  let F (p : (ℝ × ℝ) × (ℝ × ℝ)) := A p.1*(B p.2*K (z p.1) (z p.2))
  have hA : Continuous A := continuous_uncurry_helfferDbarTwice hf hχ
  have hB : Continuous B := continuous_uncurry_helfferDbarTwice hg hχ
  have hC : ContinuousOn F (D ×ˢ D') :=
    (hA.comp continuous_fst).continuousOn.mul ((hB.comp continuous_snd).continuousOn.mul hK)
  have h := integrableOn_integral_prod_of_continuousOn_compact hD hD' hC
  apply h.congr
  filter_upwards with p
  change (∫ q in D', A p*(B q*K (z p) (z q))) = A p*(∫ q in D', B q*K (z p) (z q))
  exact integral_const_mul _ _

theorem integrableOn_deformedShiftVarianceContourAreaEndpoint_integrand
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) {e r h : ℝ} {K : ℂ → ℂ → ℂ}
    (hK : let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
      let w (y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => K (z p.1) (w p.2)) (D ×ˢ Icc r h)) :
    IntegrableOn (fun p => helfferDbarTwice f χ p.1 p.2*
      (∫ y in Icc r h, helfferDbarTwice g χ e y*
        K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ((e:ℂ)+(y:ℂ)*Complex.I))) D := by
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let w (y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
  let A := uncurry (helfferDbarTwice f χ)
  let B (y : ℝ) := helfferDbarTwice g χ e y
  let F (p : (ℝ × ℝ) × ℝ) := A p.1*(B p.2*K (z p.1) (w p.2))
  have hA : Continuous A := continuous_uncurry_helfferDbarTwice hf hχ
  have hB : Continuous B :=
    (continuous_uncurry_helfferDbarTwice hg hχ).comp (continuous_const.prodMk continuous_id)
  have hC : ContinuousOn F (D ×ˢ Icc r h) :=
    (hA.comp continuous_fst).continuousOn.mul ((hB.comp continuous_snd).continuousOn.mul hK)
  have hIntegral := integrableOn_integral_prod_of_continuousOn_compact hD isCompact_Icc hC
  apply hIntegral.congr
  filter_upwards with p
  change (∫ y in Icc r h, A p*(B y*K (z p) (w y))) = A p*(∫ y in Icc r h, B y*K (z p) (w y))
  exact integral_const_mul _ _

end LevyProbe
