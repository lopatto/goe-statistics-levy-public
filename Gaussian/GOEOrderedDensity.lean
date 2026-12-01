module

public import Gaussian.GOERigidityScale
public import Gaussian.GOEDecimationGaussian
import Mathlib.LinearAlgebra.Vandermonde

/-! Ordered oscillator laws expressed as weighted Lebesgue measures. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Jun Yin's Vandermonde product agrees with the usual finite evaluation determinant. -/
theorem rigidity_vandermonde_eq_det {n : ℕ} (x : Fin n → ℝ) :
    Rigidity.vandermonde x = (Matrix.vandermonde x).det := by
  let e : {q : Fin n × Fin n // q.1 < q.2} ≃ (Σ i : Fin n, {j : Fin n // i < j}) :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Rigidity.vandermonde
  rw [← Equiv.prod_comp e.symm]
  change (∏ p : (Σ (i : Fin n), {j : Fin n // i < j}), (x p.2.val - x p.1)) = _
  rw [Fintype.prod_sigma' (fun (i : Fin n) (j : {j : Fin n // i < j}) => x j.val - x i), Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  exact (Finset.prod_subtype _ (fun j => by simp) (fun j => x j - x i)).symm

/-- The GOE oscillator weight factors into scalar Gaussian terms and the Vandermonde determinant. -/
theorem goeOscillatorWeight_eq_vandermondeGaussians {n : ℕ} (x : Fin n → ℝ) :
    goeOscillatorWeight x = (∏ i, decimationGaussian (x i)) * (Matrix.vandermonde x).det := by
  unfold goeOscillatorWeight decimationGaussian
  rw [rigidity_vandermonde_eq_det, ← Real.exp_sum, ← Finset.mul_sum, mul_comm]

/-- The ordered oscillator density before probability normalization. -/
def orderedGoeDensity (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ :=
  (Rigidity.chamber n).indicator (fun x => ENNReal.ofReal (goeOscillatorWeight x))

/-- The density of the ordered raw GOE law is measurable. -/
theorem measurable_orderedGoeDensity (n : ℕ) : Measurable (orderedGoeDensity n) :=
  (measurable_goeOscillatorWeight n).ennreal_ofReal.indicator (Rigidity.isOpen_chamber n).measurableSet

/-- The ascending eigenvalues in Hermite oscillator coordinates. -/
def orderedGoeOscillatorLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  ((goe n).map ascendingGOEEigenvalue).map (Real.sqrt ((n : ℝ) / 2) • ·)

instance orderedGoeOscillatorLaw_probability (n : ℕ) : IsProbabilityMeasure (orderedGoeOscillatorLaw n) := by
  unfold orderedGoeOscillatorLaw
  have hE : Measurable (ascendingGOEEigenvalue (n := n)) :=
    Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  have : IsProbabilityMeasure ((goe n).map ascendingGOEEigenvalue) :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hS : Measurable (fun x : Fin n → ℝ => Real.sqrt ((n : ℝ) / 2) • x) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance

/-- The ordered oscillator eigenvalue law is a scalar multiple of its explicit density. -/
theorem orderedGoeOscillatorLaw_eq_smul_density {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ≥0∞, orderedGoeOscillatorLaw n = c • (volume.withDensity (orderedGoeDensity n)) := by
  unfold orderedGoeOscillatorLaw
  rw [map_ascendingGOEEigenvalue_goe_oscillator hn]
  refine ⟨(∫⁻ x in Rigidity.chamber n, ENNReal.ofReal (goeOscillatorWeight x))⁻¹, ?_⟩
  rw [orderedGoeDensity, withDensity_indicator (Rigidity.isOpen_chamber n).measurableSet]

end LevyProbe
