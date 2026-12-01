module

public import Gaussian.GOEConditioning
public import Gaussian.MatrixBrownianQuadraticNoise
import Mathlib.MeasureTheory.Group.Convolution

/-! Deterministic-start additive Gaussian variance times compose exactly. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace LevyProbe

private theorem gaussianPi_conv_gaussianPi {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (v w : ι → ℝ≥0) :
    (Measure.pi fun i => gaussianReal (a i) (v i)) ∗
      (Measure.pi fun i => gaussianReal (b i) (w i)) =
        Measure.pi fun i => gaussianReal (a i+b i) (v i+w i) := by
  let μ (i : ι) := gaussianReal (a i) (v i)
  let ν (i : ι) := gaussianReal (b i) (w i)
  let F (_ : ι) (p : ℝ × ℝ) := p.1+p.2
  let S (p : (ι → ℝ) × (ι → ℝ)) := p.1+p.2
  have hF (i : ι) : Measurable (F i) := by unfold F; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  let _ : ∀ i, IsProbabilityMeasure (((μ i).prod (ν i)).map (F i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hF i).aemeasurable).2 inferInstance
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ ν
  change ((Measure.pi μ).prod (Measure.pi ν)).map S = _
  rw [← hE.map_eq,Measure.map_map hS hE.measurable]
  change (Measure.pi fun i => (μ i).prod (ν i)).map (fun p i => F i (p i)) = _
  rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
  apply congrArg Measure.pi
  funext i
  change (μ i) ∗ (ν i) = _
  exact gaussianReal_conv_gaussianReal

/-- A deterministic-start Gaussian perturbation is the product of the
independent real Gaussian upper entries with their exact individual means. -/
theorem gaussianFrom_eq_pi_gaussianReal {n : ℕ} (u : UpperEntries n) (s : ℝ≥0) :
    gaussianFrom u (s : ℝ) = Measure.pi (fun q => gaussianReal (u q) (upperGOEVariance s q)) := by
  let F (w : UpperEntries n) := Real.sqrt (s : ℝ) • w
  let G (w : UpperEntries n) := u+w
  let g (q : UpperIndex n) (x : ℝ) := u q+x
  let μ (q : UpperIndex n) := gaussianReal 0 (upperGOEVariance s q)
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hg (q : UpperIndex n) : Measurable (g q) := by unfold g; fun_prop
  let _ : ∀ q, IsProbabilityMeasure ((μ q).map (g q)) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (hg q).aemeasurable).2 inferInstance
  have hScale : (goe n).map F = Measure.pi μ := map_scaled_goe_eq_pi s.2
  change ((goe n).map (G ∘ F)) = _
  rw [← Measure.map_map hG hF,hScale]
  change (Measure.pi μ).map (fun w q => g q (w q)) = _
  rw [Measure.pi_map_pi (fun q => (hg q).aemeasurable)]
  apply congrArg Measure.pi
  funext q
  exact (gaussianReal_map_const_add (u q)).trans (by rw [zero_add])

/-- Mixing a fresh Gaussian increment after the deterministic-start
Gaussian flow adds the two variance times, including zero increments. -/
theorem gaussianMixture_gaussianFrom_time_add {n : ℕ} (u : UpperEntries n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gaussianMixture (gaussianFrom u s) t = gaussianFrom u (s+t) := by
  let S : ℝ≥0 := ⟨s,hs⟩
  let T : ℝ≥0 := ⟨t,ht⟩
  let x := gaussianFrom u s
  let v := fun w : UpperEntries n => Real.sqrt t • w
  let F (p : UpperEntries n × UpperEntries n) := p.1+p.2
  have hv : Measurable v := by unfold v; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hProd := Measure.map_prod_map x (goe n) measurable_id hv
  rw [Measure.map_id] at hProd
  have hx : gaussianMixture x t = x ∗ ((goe n).map v) := by
    unfold gaussianMixture Measure.conv
    rw [hProd,Measure.map_map hF (measurable_id.prodMap hv)]
    rfl
  have hvs : (goe n).map v = Measure.pi (fun q => gaussianReal 0 (upperGOEVariance T q)) :=
    map_scaled_goe_eq_pi ht
  have hAdd (q : UpperIndex n) : upperGOEVariance S q+upperGOEVariance T q =
      upperGOEVariance (S+T) q := by
    apply NNReal.eq
    simp only [NNReal.coe_add,coe_upperGOEVariance,add_mul]
  rw [hx,hvs,show x = Measure.pi (fun q => gaussianReal (u q) (upperGOEVariance S q)) from
    gaussianFrom_eq_pi_gaussianReal u S,gaussianPi_conv_gaussianPi]
  simp only [add_zero,hAdd]
  exact (gaussianFrom_eq_pi_gaussianReal u (S+T)).symm

end LevyProbe
