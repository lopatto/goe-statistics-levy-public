module

public import Gaussian.DysonGaussianWindowSelection
public import Gaussian.DysonWindowGOEEndpoint

/-! Transfer an exact retained-start Dyson law to its original matrix marginal. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- If the ordered initial law is the spectrum of a matrix law, the
native Dyson endpoint is the spectrum of that matrix law after adding
independent GOE noise of exactly the physical variance time. -/
theorem DysonGaussianWindowSelection.hasLaw_matrix_endpoint {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {d : Ω → Fin n → ℝ} {C X : Ω → DysonWindowPath n T}
    (hX : DysonGaussianWindowSelection P T d C X) (μ : Measure (UpperEntries n))
    [IsProbabilityMeasure μ] (hd : P.map d = μ.map ascendingGOEEigenvalue)
    (t : Icc (0:ℝ) (T:ℝ)) :
    HasLaw (fun ω => X ω t) ((gaussianMixture μ t.val).map ascendingGOEEigenvalue) P := by
  let K (p : (Fin n → ℝ) × UpperEntries n) :=
    (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t.val • p.2))
  have hDiag : Measurable (diagonalEntries (n:=n)) := by
    apply Measurable.of_eval
    intro i
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hS : Measurable (fun y : UpperEntries n => Real.sqrt t.val • y) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  have hK : Measurable K := measurable_fst.prodMk
    (hEig.comp ((hDiag.comp measurable_fst).add (hS.comp measurable_snd)))
  have h := (hasLaw_map (measurable_snd (α:=Fin n → ℝ) (β:=Fin n → ℝ)).aemeasurable).comp
    (hX.endpoint t)
  have hPush : ((((P.map d).prod (goe n)).map K).map Prod.snd) =
      (gaussianMixture μ t.val).map ascendingGOEEigenvalue := by
    rw [Measure.map_map measurable_snd hK,hd]
    exact map_diagonalGaussianSpectrum_eq_gaussianMixture μ t.val
  exact ⟨h.aemeasurable,h.map_eq.trans hPush⟩

end LevyProbe
