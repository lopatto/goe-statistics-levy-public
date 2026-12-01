module

public import Gaussian.SchurFluctuationAveragingDiagonal
public import Gaussian.ShiftGaussianIBP
import Local.CavityProduct

/-! The deleted diagonal increment is exactly centered against any bounded
measurable phase of the complementary cavity. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- The diagonal Gaussian increment has zero expectation against a test
depending only on the deleted minor. -/
theorem integral_mul_gaussianDiagonalIncrement_minor_eq_zero
    {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ)
    {T : UpperEntries n → ℂ} (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    (∫ w, (gaussianDiagonalIncrement u w i : ℂ)*T (zeroSites w {i}) ∂gaussianFrom u t) = 0 := by
  classical
  let ν (_ : UpperIndex n) := gaussianReal 0 1
  let P := Measure.pi ν
  let Q : Measure ℝ := gaussianReal 0 1
  let g := gaussianFromStandardUpper u t
  let k := rowUpperIndex i i
  let d := Real.sqrt t*(Real.sqrt n)⁻¹*Real.sqrt 2
  let F (x : UpperEntries n) := T (zeroSites (g x) {i})
  have hg : Measurable g := measurable_gaussianFromStandardUpper u t
  have hF : Measurable F := hT.comp ((measurable_zeroSites {i}).comp hg)
  have hMask (w : UpperEntries n) (s : ℝ) :
      zeroSites (g (Function.update w k s)) {i} = zeroSites (g w) {i} := by
    funext a
    by_cases ha : a.val.1 ∈ ({i} : Finset (Fin n)) ∨ a.val.2 ∈ ({i} : Finset (Fin n))
    · simp only [zeroSites, ha, ite_true]
    · have hne : a ≠ k := by
        intro he
        subst a
        apply ha
        simp [k,rowUpperIndex]
      simp only [zeroSites, ha, ite_false, g, gaussianFromStandardUpper, Function.update_of_ne hne]
  have hDiff (w : UpperEntries n) (s : ℝ) :
      HasDerivAt (fun v => F (Function.update w k v)) 0 s := by
    have he : (fun v => F (Function.update w k v)) = fun _ => F w :=
      funext fun v => congrArg T (hMask w v)
    rw [he]
    exact hasDerivAt_const s (F w)
  let _ : ∀ j, IsProbabilityMeasure (ν j) := fun _ => by dsimp only [ν]; infer_instance
  have h := integral_mul_gaussian_coordinate_complex Q ν k (v := 1) rfl one_ne_zero
    (f := fun p : ℝ × UpperEntries n => F p.2) (f' := fun _ => 0)
    (hF.comp measurable_snd) measurable_const
    (fun p => hC (zeroSites (g p.2) {i})) (fun _ => (norm_zero : ‖(0:ℂ)‖=0).le)
    (fun _ w s => hDiff w s)
  have hm : Measurable (fun w : UpperEntries n => (w k : ℂ)*F w) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k)).mul hF
  have hsnd : MeasurePreserving Prod.snd (Q.prod P) P := measurePreserving_snd
  have hProj : (∫ p : ℝ × UpperEntries n, (p.2 k : ℂ)*F p.2 ∂(Q.prod P)) =
      ∫ w, (w k : ℂ)*F w ∂P := by
    simpa only [hsnd.map_eq] using
      (integral_map (μ := Q.prod P) hsnd.measurable.aemeasurable hm.aestronglyMeasurable).symm
  have hZero : (∫ w, (w k : ℂ)*F w ∂P) = 0 := by
    rw [← hProj]
    simpa only [P, integral_zero, mul_zero] using h
  have hΔ (x : UpperEntries n) : gaussianDiagonalIncrement u (g x) i = d*x k := by
    have hi : k.val.1 = k.val.2 := by simp [k,rowUpperIndex]
    change g x k - u k = _
    simp only [g,gaussianFromStandardUpper,hi,ite_true,add_sub_cancel_left,d]
    ring
  have hS : Measurable (fun w : UpperEntries n =>
      (gaussianDiagonalIncrement u w i : ℂ)*T (zeroSites w {i})) := by
    have hΔm : Measurable (gaussianDiagonalIncrement u · i) := (measurable_pi_apply k).sub_const _
    exact (Complex.continuous_ofReal.measurable.comp hΔm).mul (hT.comp (measurable_zeroSites {i}))
  rw [← map_gaussianFromStandardUpper, integral_map hg.aemeasurable hS.aestronglyMeasurable]
  change (∫ x, (gaussianDiagonalIncrement u (g x) i : ℂ)*F x ∂P) = 0
  simp_rw [hΔ, Complex.ofReal_mul, mul_assoc]
  rw [integral_const_mul, hZero, mul_zero]

end LevyProbe
