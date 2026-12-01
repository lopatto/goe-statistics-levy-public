module

public import Gaussian.GOE

/-! The law of one fresh Gaussian increment in a measurable state-dependent orthogonal frame. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace LevyProbe

/-- Conjugation by a measurable state-dependent frame is Borel on the product. -/
theorem measurable_stateConjugation {n : ℕ} {X : Type*} [MeasurableSpace X]
    {U : X → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) :
    Measurable (fun p : X × UpperEntries n => orthogonalConjugation (U p.1) p.2) := by
  apply measurable_pi_iff.mpr
  intro q
  have hEval (i j : Fin n) : Measurable (fun p : X × UpperEntries n =>
      (U p.1 : Matrix (Fin n) (Fin n) ℝ) i j) :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
      (measurable_subtype_coe.comp (hU.comp measurable_fst))
  have hFill (i j : Fin n) : Measurable (fun p : X × UpperEntries n => symmetricFill p.2 i j) :=
    (measurable_pi_apply (⟨(min i j, max i j), min_le_max⟩ : UpperIndex n)).comp measurable_snd
  simp_rw [orthogonalConjugation_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (Finset.measurable_sum _ fun k _ => (hEval _ _).mul (hFill _ _)).mul (hEval _ _)

/-- A fresh GOE array stays independent of the state after conjugation by a measurable
orthogonal matrix selected from that state. -/
theorem map_prod_goe_stateConjugation {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : X → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) :
    (μ.prod (goe n)).map (fun p : X × UpperEntries n =>
      (p.1, orthogonalConjugation (U p.1) p.2)) = μ.prod (goe n) := by
  let R (p : X × UpperEntries n) := (p.1, orthogonalConjugation (U p.1) p.2)
  have hR : Measurable R := measurable_fst.prodMk (measurable_stateConjugation hU)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ p, f p ∂((μ.prod (goe n)).map R)) = _
  have hfR : Measurable (fun p => f (R p)) := hf.comp hR
  rw [lintegral_map hf hR, lintegral_prod (fun p => f (R p)) hfR.aemeasurable,
    lintegral_prod f hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hMx : Measurable (fun w : UpperEntries n => f (x,w)) := hf.comp measurable_prodMk_left
  have h := measurePreserving_orthogonalConjugation_goe (U x)
  change (∫⁻ w, f (x, orthogonalConjugation (U x) w) ∂goe n) = _
  rw [← lintegral_map hMx h.measurable, h.map_eq]

/-- In variance time `s`, the diagonal projection of the fresh normalized GOE noise. -/
def scaledGOEDiagonal {n : ℕ} (s : ℝ) (w : UpperEntries n) (i : Fin n) : ℝ :=
  Real.sqrt s * w ⟨(i,i), le_rfl⟩

/-- The diagonal projection at a fixed variance time is Borel measurable. -/
theorem measurable_scaledGOEDiagonal (n : ℕ) (s : ℝ) :
    Measurable (scaledGOEDiagonal (n := n) s) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply _).const_mul _

/-- Each coordinate of the scaled GOE diagonal is an independent real Gaussian
with variance `2s/n`. -/
theorem map_goe_scaledGOEDiagonal (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (goe n).map (scaledGOEDiagonal s) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (⟨2*s / (n : ℝ), by positivity⟩ : NNReal) := by
  let e (i : Fin n) : UpperIndex n := ⟨(i,i), le_rfl⟩
  have he : Function.Injective e := fun _ _ h => congrArg (fun q : UpperIndex n => q.val.1) h
  let ν (q : UpperIndex n) := gaussianReal 0
    (⟨(if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ), by positivity⟩ : NNReal)
  let _ : ∀ q, IsProbabilityMeasure (ν q) := fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hProd : iIndepFun (fun q (w : UpperEntries n) => Real.sqrt s * w q) (goe n) :=
    iIndepFun_pi (μ := ν) fun _ => (measurable_id.const_mul (Real.sqrt s)).aemeasurable
  have hDiag := iIndepFun.precomp (g := e) he hProd
  have hm (i : Fin n) : Measurable (fun w : UpperEntries n => Real.sqrt s * w (e i)) :=
    (measurable_pi_apply _).const_mul _
  change (goe n).map (fun w i => Real.sqrt s * w (e i)) = _
  rw [hDiag.map_fun_eq_pi_map fun i => (hm i).aemeasurable]
  congr 1
  funext i
  have hEv := measurePreserving_eval ν (e i)
  change (Measure.pi ν).map (fun w => Real.sqrt s * w (e i)) = _
  rw [show (fun w : UpperEntries n => Real.sqrt s * w (e i)) =
      (Real.sqrt s * ·) ∘ fun w => w (e i) by rfl,
    ← Measure.map_map (by fun_prop) hEv.measurable, hEv.map_eq]
  let v : NNReal := ⟨2 / (n : ℝ), by positivity⟩
  have hv : ν (e i) = gaussianReal 0 v := by simp only [ν, e, ite_true, v]
  rw [hv]
  calc
    _ = gaussianReal (Real.sqrt s * 0) (⟨(Real.sqrt s)^2, sq_nonneg _⟩ * v) :=
      gaussianReal_map_const_mul (μ := 0) (v := v) (Real.sqrt s)
    _ = _ := by
      rw [mul_zero]
      congr 1
      apply NNReal.eq
      change (Real.sqrt s)^2 * (2 / (n : ℝ)) = 2*s / (n : ℝ)
      rw [Real.sq_sqrt hs]
      ring

/-- The diagonal increment in the state-dependent orthogonal frame is independent of
the state, with exact variance `2s/n` per coordinate. -/
theorem map_prod_goe_rotatedDiagonal {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : X → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U)
    {s : ℝ} (hs : 0 ≤ s) :
    (μ.prod (goe n)).map (fun p : X × UpperEntries n =>
      (p.1, scaledGOEDiagonal s (orthogonalConjugation (U p.1) p.2))) =
      μ.prod (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨2*s / (n : ℝ), by positivity⟩ : NNReal)) := by
  let R (p : X × UpperEntries n) := (p.1, orthogonalConjugation (U p.1) p.2)
  have hR : Measurable R := measurable_fst.prodMk (measurable_stateConjugation hU)
  have hD := (measurable_id : Measurable (id : X → X)).prodMap (measurable_scaledGOEDiagonal n s)
  change (μ.prod (goe n)).map (Prod.map id (scaledGOEDiagonal s) ∘ R) = _
  rw [← Measure.map_map hD hR, map_prod_goe_stateConjugation μ hU,
    ← Measure.map_prod_map μ (goe n) measurable_id (measurable_scaledGOEDiagonal n s),
    Measure.map_id, map_goe_scaledGOEDiagonal n hs]


/-- Orthogonal conjugation of a fresh scaled GOE increment preserves its product law with the state. -/
theorem map_prod_scaled_goe_stateConjugation {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : X → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) (s : ℝ) :
    (μ.prod ((goe n).map (fun w : UpperEntries n => Real.sqrt s • w))).map
      (fun p : X × UpperEntries n => (p.1, orthogonalConjugation (U p.1) p.2)) =
        μ.prod ((goe n).map (fun w : UpperEntries n => Real.sqrt s • w)) := by
  let f (w : UpperEntries n) := Real.sqrt s • w
  let R (p : X × UpperEntries n) := (p.1, orthogonalConjugation (U p.1) p.2)
  let S := Prod.map (id : X → X) f
  have hf : Measurable f := by unfold f; fun_prop
  have hR : Measurable R := measurable_fst.prodMk (measurable_stateConjugation hU)
  have hS : Measurable S := measurable_id.prodMap hf
  have hPush : (μ.prod (goe n)).map S = μ.prod ((goe n).map f) := by
    unfold S
    rw [← Measure.map_prod_map μ (goe n) measurable_id hf, Measure.map_id]
  have hComp : R ∘ S = S ∘ R := by
    funext p
    change (p.1, orthogonalConjugation (U p.1) (Real.sqrt s • p.2)) =
      (p.1, Real.sqrt s • orthogonalConjugation (U p.1) p.2)
    rw [map_smul]
  change (μ.prod ((goe n).map f)).map R = _
  rw [← hPush, Measure.map_map hR hS, hComp, ← Measure.map_map hS hR, map_prod_goe_stateConjugation μ hU]

/-- Projecting the real diagonal of an already scaled GOE increment gives independent
coordinates, each with variance `2s/n`. -/
theorem map_scaled_goe_diagonal {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ((goe n).map (fun w : UpperEntries n => Real.sqrt s • w)).map (scaledGOEDiagonal 1) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (⟨2*s / (n : ℝ), by positivity⟩ : NNReal) := by
  rw [Measure.map_map (measurable_scaledGOEDiagonal n 1) (by fun_prop)]
  have h : scaledGOEDiagonal 1 ∘ (fun w : UpperEntries n => Real.sqrt s • w) = scaledGOEDiagonal s := by
    funext w i
    simp [scaledGOEDiagonal, Pi.smul_apply]
  rw [h, map_goe_scaledGOEDiagonal n hs]

/-- The real upper coordinates of a complex ambient matrix. -/
def realUpperEntries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : UpperEntries n :=
  fun q => (A q.val.1 q.val.2).re

/-- Real upper-coordinate projection is Borel measurable. -/
theorem measurable_realUpperEntries (n : ℕ) :
    Measurable (realUpperEntries (n := n)) := by
  apply measurable_pi_iff.mpr
  intro q
  exact Complex.continuous_re.measurable.comp
    ((measurable_pi_apply q.val.2).comp (measurable_pi_apply q.val.1))

/-- The real upper entries of Tau Ceti's ambient `β = 1` Gaussian law
have the manuscript GOE normalization. -/
theorem map_gaussianEnsembleLaw_one_realUpperEntries (n : ℕ) :
    (TauCeti.Probability.gaussianEnsembleLaw 1 n).map realUpperEntries = goe n := by
  let F (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  rw [TauCeti.Probability.gaussianEnsembleLaw_one_eq_map_goeMeasure]
  change ((TauCeti.Probability.goeMeasure n).map F).map realUpperEntries = _
  rw [Measure.map_map (measurable_realUpperEntries n) hF,
    show realUpperEntries ∘ F = TauCeti.symmetricCoordinates n from
      funext fun A => funext fun q => by
        simp only [Function.comp_apply, realUpperEntries, F, Matrix.map_apply, Complex.ofReal_re,
          TauCeti.symmetricCoordinates_apply],
    goeMeasure_map_upperCoordinates]

/-- Real upper coordinates transport the ambient variance-`s` Gaussian increment
law at `β = 1` to `sqrt s` times the manuscript GOE. -/
theorem map_scaled_gaussianEnsembleLaw_one_realUpperEntries (n : ℕ) (s : ℝ) :
    ((TauCeti.Probability.gaussianEnsembleLaw 1 n).map
        (fun A : Matrix (Fin n) (Fin n) ℂ => Real.sqrt s • A)).map realUpperEntries =
      (goe n).map (fun w : UpperEntries n => Real.sqrt s • w) := by
  have h := measurable_realUpperEntries n
  have hC : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => Real.sqrt s • A) := by fun_prop
  have hR : Measurable (fun w : UpperEntries n => Real.sqrt s • w) := by fun_prop
  rw [← map_gaussianEnsembleLaw_one_realUpperEntries n, Measure.map_map h hC, Measure.map_map hR h]
  congr 1
  funext A q
  change (Real.sqrt s • A q.val.1 q.val.2).re = Real.sqrt s * (A q.val.1 q.val.2).re
  simp

end LevyProbe
