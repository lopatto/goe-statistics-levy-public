module

public import Gaussian.MatrixBrownianLaw
public import Gaussian.BrownianDyadicLaw
public import Gaussian.GOEConditioning

/-! Exact addition of the Gaussian variance times in the upper-coordinate matrix law. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- A second independent normalized GOE increment adds its variance
time to the original deterministic Gaussian deformation. -/
theorem gaussianMixture_gaussianFrom_eq {n : ℕ} (x : UpperEntries n) (s t : ℝ≥0) :
    gaussianMixture (gaussianFrom x (s:ℝ)) (t:ℝ) = gaussianFrom x ((s+t:ℝ≥0):ℝ) := by
  obtain ⟨P,B,hP,hB,hInd⟩ := exists_independent_isBrownianReal (ι:=Fin n × Fin n)
  let _ := hP
  let Ω := Fin n × Fin n → brownianDyadicTimes → ℝ
  let H₀ := (symmetricFill x).map Complex.ofReal
  let M := TauCeti.Probability.matrixBrownian 1 n H₀ B
  let U := Matrix (Fin n) (Fin n) ℂ
  let V := UpperEntries n
  let L (ω : Ω) := realUpperEntries (M s ω)
  let R (ω : Ω) := realUpperEntries (M (s+t) ω-M s ω)
  let scaled (w : V) := Real.sqrt (t:ℝ) • w
  let A (p : V × V) := p.1+p.2
  let past (f : Iic s → U) := realUpperEntries (f ⟨s,le_rfl⟩)
  let inc (f : ℝ≥0 → U) := realUpperEntries (f t)
  have hPre (i : Fin n × Fin n) := (hB i).toIsPreBrownianReal
  have hPast : Measurable past := (measurable_realUpperEntries n).comp (measurable_pi_apply _)
  have hInc : Measurable inc := (measurable_realUpperEntries n).comp (measurable_pi_apply _)
  have hIndependent : IndepFun L R P :=
    (TauCeti.Probability.indepFun_matrixBrownian_shift (β:=1) (H₀:=H₀) hPre hInd s).symm.comp hPast hInc
  have hL : HasLaw L (gaussianFrom x (s:ℝ)) P := hasLaw_realUpperEntries_matrixBrownian hPre hInd x s
  have hR : HasLaw R ((goe n).map scaled) P := by
    have h := hasLaw_realUpperEntries_matrixBrownian_sub hPre hInd H₀
      (show s ≤ s+t from le_add_of_nonneg_right t.2)
    simpa only [R,M,scaled,add_tsub_cancel_left] using h
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hScaled : Measurable scaled := Measurable.of_eval fun k => (measurable_pi_apply k).const_mul _
  have hJoint := hIndependent.hasLaw_prod hL hR
  have hSum := (hasLaw_map hA.aemeasurable).comp hJoint
  have hEq : (A ∘ fun ω => (L ω,R ω)) = fun ω => realUpperEntries (M (s+t) ω) := by
    funext ω k
    change (M s ω k.val.1 k.val.2).re+((M (s+t) ω-M s ω) k.val.1 k.val.2).re = _
    rw [Matrix.sub_apply,Complex.sub_re]
    change _ = (M (s+t) ω k.val.1 k.val.2).re
    ring
  have hPush : ((gaussianFrom x (s:ℝ)).prod ((goe n).map scaled)).map A =
      gaussianMixture (gaussianFrom x (s:ℝ)) (t:ℝ) := by
    rw [← Measure.map_id (μ:=gaussianFrom x (s:ℝ)),
      Measure.map_prod_map (gaussianFrom x (s:ℝ)) (goe n) measurable_id hScaled,
      Measure.map_map hA (measurable_id.prodMap hScaled)]
    unfold gaussianMixture
    rw [Measure.map_id]
    rfl
  calc
    _ = P.map (A ∘ fun ω => (L ω,R ω)) := hPush.symm.trans hSum.map_eq.symm
    _ = _ := by rw [hEq]; exact (hasLaw_realUpperEntries_matrixBrownian hPre hInd x (s+t)).map_eq

end LevyProbe
