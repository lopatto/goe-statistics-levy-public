module

public import Gaussian.GOEConditioning
public import Gaussian.ShiftCharacteristicLaw
import Gaussian.ShiftExpectationBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact Gaussian mixture conditioning and the transfer of uniform good-seed characteristic damping. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

private theorem charFun_gaussianFrom_map_eq_noiseIntegral {n : ℕ}
    {F : UpperEntries n → ℝ} (hF : Measurable F) (u : UpperEntries n) (t s : ℝ) :
    charFun ((gaussianFrom u t).map F) s =
      ∫ w, Complex.exp ((s : ℂ)*(F (addGaussian t (u,w)) : ℂ)*Complex.I) ∂goe n := by
  have hAdd : Measurable (addGaussian (n := n) t) := by unfold addGaussian; fun_prop
  have hExp : Measurable (fun v : ℝ => Complex.exp ((s : ℂ)*(v : ℂ)*Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map hF.aemeasurable hExp.aestronglyMeasurable,gaussianFrom]
  exact integral_map (hAdd.comp measurable_prodMk_left).aemeasurable
    (hExp.comp hF).aestronglyMeasurable

/-- The actual random-start Gaussian deformation averages the conditional
characteristic functions under the independent seed law. -/
theorem charFun_gaussianMixture_map_eq_integral {n : ℕ} (μ : Measure (UpperEntries n))
    [IsProbabilityMeasure μ] {F : UpperEntries n → ℝ} (hF : Measurable F) (t s : ℝ) :
    charFun ((gaussianMixture μ t).map F) s =
      ∫ u, charFun ((gaussianFrom u t).map F) s ∂μ := by
  have hAdd : Measurable (addGaussian (n := n) t) := by unfold addGaussian; fun_prop
  have hExp : Measurable (fun v : ℝ => Complex.exp ((s : ℂ)*(v : ℂ)*Complex.I)) := by fun_prop
  let G (x : UpperEntries n × UpperEntries n) := Complex.exp ((s : ℂ)*(F (addGaussian t x) : ℂ)*Complex.I)
  have hG : Measurable G := hExp.comp (hF.comp hAdd)
  have hGI : Integrable G (μ.prod (goe n)) := (integrable_const (1:ℝ)).mono'
    hG.aestronglyMeasurable (ae_of_all _ fun x => by
      dsimp only [G]
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im])
  have hH : Measurable (fun u : UpperEntries n => Complex.exp ((s : ℂ)*(F u : ℂ)*Complex.I)) := hExp.comp hF
  rw [charFun_apply_real,integral_map hF.aemeasurable hExp.aestronglyMeasurable,gaussianMixture,
    integral_map hAdd.aemeasurable hH.aestronglyMeasurable,integral_prod G hGI]
  simp_rw [charFun_gaussianFrom_map_eq_noiseIntegral hF]
  rfl

/-- Damping on a measurable good set of seeds transfers to the mixture
with an additive error bounded by the bad-seed probability. -/
theorem norm_charFun_gaussianMixture_map_le_of_good {n : ℕ} {μ : Measure (UpperEntries n)}
    [IsProbabilityMeasure μ] {F : UpperEntries n → ℝ} (hF : Measurable F) (t s : ℝ)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G) {a : ℝ} (ha : 0 ≤ a)
    (hGood : ∀ u ∈ G, ‖charFun ((gaussianFrom u t).map F) s‖ ≤ a) :
    ‖charFun ((gaussianMixture μ t).map F) s‖ ≤ a+μ.real Gᶜ := by
  let V (u : UpperEntries n) := charFun ((gaussianFrom u t).map F) s
  have hAdd : Measurable (addGaussian (n := n) t) := by unfold addGaussian; fun_prop
  have hExp : Measurable (fun v : ℝ => Complex.exp ((s : ℂ)*(v : ℂ)*Complex.I)) := by fun_prop
  let X (x : UpperEntries n × UpperEntries n) := Complex.exp ((s : ℂ)*(F (addGaussian t x) : ℂ)*Complex.I)
  have hX : Measurable X := hExp.comp (hF.comp hAdd)
  have hV : Measurable V := by
    have h := hX.stronglyMeasurable.integral_prod_right' (ν := goe n)
    have hVeq (u : UpperEntries n) : V u = ∫ w, X (u,w) ∂goe n :=
      charFun_gaussianFrom_map_eq_noiseIntegral hF u t s
    rw [show V = (fun u => ∫ w, X (u,w) ∂goe n) from funext hVeq]
    exact h.measurable
  have hBound (u : UpperEntries n) : ‖V u‖ ≤ 1 := by
    let _ : IsProbabilityMeasure ((gaussianFrom u t).map F) :=
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
    exact norm_charFun_le_one s
  rw [charFun_gaussianMixture_map_eq_integral μ hF t s]
  refine (norm_integral_le_integral_norm (f := V)).trans ?_
  simpa only [one_mul] using (integral_le_of_nonneg_of_good_event hV.norm (fun u => norm_nonneg (V u))
    hG ha hGood hBound)

end LevyProbe
