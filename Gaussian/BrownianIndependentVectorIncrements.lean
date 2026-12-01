module

public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.HasLaw

/-! The exact time-major product law for independent standard Brownian coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Independent Brownian coordinates give independent Gaussian increments
on every deterministic grid, with the product law ordered by time interval. -/
theorem hasLaw_independentBrownian_vector_increments {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    (hInd : iIndepFun (fun i ω t => W i t ω) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) i => W i (t (j.val+1)) ω-W i (t j.val) ω)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : ι => gaussianReal 0 (t (j.val+1)-t j.val)) P := by
  let μ (j : Fin m) := gaussianReal 0 (t (j.val+1)-t j.val)
  let E (f : ℝ≥0 → ℝ) (j : Fin m) := f (t (j.val+1))-f (t j.val)
  have hE : Measurable E := Measurable.of_eval fun j =>
    (measurable_pi_apply (t (j.val+1))).sub (measurable_pi_apply (t j.val))
  have hMarg (i : ι) (j : Fin m) :
      HasLaw (fun ω => W i (t (j.val+1)) ω-W i (t j.val) ω) (μ j) P := by
    have hp := ht (Nat.le_succ j.val)
    have he : nndist (t (j.val+1)).val (t j.val).val = t (j.val+1)-t j.val := by
      apply NNReal.eq
      have hp' : (t j.val:ℝ) ≤ (t (j.val+1):ℝ) := hp
      rw [coe_nndist,Real.dist_eq,NNReal.coe_sub hp]
      exact abs_of_nonneg (sub_nonneg.mpr hp')
    change HasLaw (W i (t (j.val+1))-W i (t j.val)) (μ j) P
    simpa only [he,μ] using (hW i).hasLaw_sub (t (j.val+1)) (t j.val)
  have hRows (i : ι) : HasLaw (fun ω j => W i (t (j.val+1)) ω-W i (t j.val) ω)
      (Measure.pi μ) P :=
    ((hW i).hasIndepIncrements.nat ht |>.precomp Fin.val_injective).hasLaw_pi (hMarg i)
  have hC := (hInd.comp (fun _ => E) (fun _ => hE)).hasLaw_pi hRows
  let μ₁ (_ : ι) (j : Fin m) := μ j
  let μ₂ (j : Fin m) (_ : ι) := μ j
  let e := Equiv.prodComm ι (Fin m)
  have hc₁ := TauCeti.measurePreserving_curry μ₁
  have hc₂ := TauCeti.measurePreserving_curry μ₂
  have hc₃ := measurePreserving_piCongrLeft (fun p : Fin m × ι => μ p.1) e
  have hTranspose : MeasurePreserving (fun f : ι → Fin m → ℝ => fun j i => f i j)
      (Measure.pi fun _ : ι => Measure.pi μ) (Measure.pi fun j : Fin m => Measure.pi fun _ : ι => μ j) := by
    have hh := hc₂.comp (hc₃.comp (hc₁.symm (MeasurableEquiv.curry ι (Fin m) ℝ)))
    convert hh using 1
    ext f j i
    change f i j = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) (Function.uncurry f) (e (i,j))
    exact (MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ : Fin m × ι => ℝ) (Function.uncurry f) (i,j)).symm
  exact hTranspose.hasLaw.comp hC

end LevyProbe
