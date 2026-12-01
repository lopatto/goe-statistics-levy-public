module

public import Gaussian.SchurFluctuationAveragingDiagonal
public import Gaussian.SchurGaussianRowScaling
import Local.CavityProduct

/-! Exact independence of the off-diagonal Gaussian row, diagonal increment, and cavity. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

private theorem measurePreserving_cavitySplitWithDiagonal
    {n : ℕ} (i : Fin n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : UpperEntries n =>
      (((cavitySplit i x).1,symmetricFill x i i),(cavitySplit i x).2))
      (Measure.pi fun _ : UpperIndex n => μ)
      (((Measure.pi fun _ : {j : Fin n // j ≠ i} => μ).prod μ).prod
        (Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => μ)) := by
  let J := {j : Fin n // j ≠ i}
  let J₀ := {j : Fin n // ¬ j ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  let d : J₀ := ⟨i,by simp⟩
  have hDiag : MeasurePreserving (fun x : J₀ → ℝ => x d) (Measure.pi fun _ : J₀ => μ) μ :=
    measurePreserving_eval _ _
  have hRow := ((MeasurePreserving.id (Measure.pi fun _ : J => μ)).prod hDiag).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun j => j ≠ i))
  exact (hRow.prod (MeasurePreserving.id (Measure.pi fun _ : M => μ))).comp
    (measurePreserving_upperPairs_row_minor μ i)

/-- For a diagonal deformation, the true off-diagonal row and diagonal
increment are independent of each other and of the true cavity. Their
Gaussian variances are exactly t/n and 2t/n respectively. -/
theorem measurePreserving_gaussianFrom_row_diagonal_minor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (fun w : UpperEntries n =>
      (((cavitySplit i w).1,gaussianDiagonalIncrement u w i),zeroSites w {i}))
      (gaussianFrom u t)
      (((Measure.pi fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 (Real.toNNReal (t/(n : ℝ)))).prod
        (gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ))))).prod
        ((gaussianFrom u t).map (fun w => zeroSites w {i}))) := by
  let J := {j : Fin n // j ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a}
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let R := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : M => gaussianReal 0 1
  let Z := gaussianReal 0 1
  let μ := gaussianFrom u t
  let g := gaussianFromStandardUpper u t
  let S (x : UpperEntries n) := (((cavitySplit i x).1,symmetricFill x i i),(cavitySplit i x).2)
  let m (x : UpperEntries n) := zeroSites x {i}
  let f (v : M → ℝ) := paddedCavityMinor i (fun a => u a + Real.sqrt t * ((Real.sqrt n)⁻¹ *
    ((if a.val.val.1 = a.val.val.2 then Real.sqrt 2 else 1) * v a)))
  let d := Real.sqrt t*(Real.sqrt n)⁻¹
  let d₂ := d*Real.sqrt 2
  let xScale (v : J → ℝ) (j : J) := d*v j
  let zScale (z : ℝ) := d₂*z
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : d^2 = t/(n : ℝ) := by
    unfold d
    rw [mul_pow,inv_pow,Real.sq_sqrt ht,Real.sq_sqrt hn.le,div_eq_mul_inv]
  have hd₂ : d₂^2 = 2*t/(n : ℝ) := by
    rw [show d₂ = d*Real.sqrt 2 by rfl,mul_pow,hd,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hS : MeasurePreserving S P ((R.prod Z).prod Q) :=
    measurePreserving_cavitySplitWithDiagonal i (gaussianReal 0 1)
  have hg : MeasurePreserving g P μ :=
    ⟨measurable_gaussianFromStandardUpper u t,map_gaussianFromStandardUpper u t⟩
  have hm : Measurable m := measurable_zeroSites {i}
  have hf : Measurable f := (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have hfEq (x : UpperEntries n) : f (S x).2 = m (g x) :=
    paddedCavityMinor_cavitySplit i (g x)
  have hMinor : MeasurePreserving f Q (μ.map m) := by
    refine ⟨hf,?_⟩
    have hProj : MeasurePreserving (fun x => (S x).2) P Q := measurePreserving_snd.comp hS
    rw [← hProj.map_eq, Measure.map_map hf hProj.measurable, ← hg.map_eq, Measure.map_map hm hg.measurable]
    congr 1
    exact funext hfEq
  have hRow : MeasurePreserving xScale R (Measure.pi fun _ : J => gaussianReal 0 (Real.toNNReal (t/(n : ℝ)))) := by
    simpa only [xScale,hd] using (measurePreserving_scale_standardGaussianPi (J := J) d)
  have hD : MeasurePreserving zScale Z (gaussianReal 0 (Real.toNNReal (2*t/(n : ℝ)))) := by
    simpa only [zScale,hd₂] using measurePreserving_scale_standardGaussian d₂
  have hRowEq (x : UpperEntries n) (j : J) : (cavitySplit i (g x)).1 j = d*((S x).1.1 j) := by
    let a := rowUpperIndex i j.val
    have ha : a.val.1 ≠ a.val.2 := by
      rcases le_total i j.val with h | h
      · simpa only [a,rowUpperIndex,min_eq_left h,max_eq_right h] using Ne.symm j.property
      · simpa only [a,rowUpperIndex,min_eq_right h,max_eq_left h] using j.property
    have hau : u a = 0 := hu i j.val (Ne.symm j.property)
    change g x a = d*x a
    unfold g gaussianFromStandardUpper d
    rw [hau,ite_eq_right ha,one_mul,zero_add,mul_assoc]
  have hDiagEq (x : UpperEntries n) : gaussianDiagonalIncrement u (g x) i = d₂*(S x).1.2 := by
    let a := rowUpperIndex i i
    have ha : a.val.1 = a.val.2 := by simp [a,rowUpperIndex]
    change g x a-u a = d₂*x a
    simp only [g,gaussianFromStandardUpper,ha,ite_true,add_sub_cancel_left,d₂,d]
    ring
  have hAll := ((hRow.prod hD).prod hMinor).comp hS
  let S' (w : UpperEntries n) := (((cavitySplit i w).1,gaussianDiagonalIncrement u w i),m w)
  have hRMeas : Measurable (fun w : UpperEntries n => (cavitySplit i w).1) :=
    .of_eval fun (j : J) => measurable_pi_apply (rowUpperIndex i j.val)
  have hDMeas : Measurable (fun w : UpperEntries n => gaussianDiagonalIncrement u w i) :=
    (measurable_pi_apply (rowUpperIndex i i)).sub_const _
  have hS' : Measurable S' := (hRMeas.prodMk hDMeas).prodMk hm
  have hBoth := hAll.congr (hS'.comp hg.measurable) (Filter.Eventually.of_forall fun x =>
    Prod.ext (Prod.ext (funext (hRowEq x)).symm (hDiagEq x).symm) (hfEq x))
  refine ⟨hS',?_⟩
  change μ.map S' = _
  rw [← hg.map_eq, Measure.map_map hS' hg.measurable, hBoth.map_eq]

end LevyProbe
