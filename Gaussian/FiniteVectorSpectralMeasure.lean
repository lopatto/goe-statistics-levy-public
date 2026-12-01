module

public import Gaussian.SpectralMeasureStieltjes
import Mathlib.MeasureTheory.Measure.Real

/-! The normalized empirical law of a finite real spectrum in a fixed coordinate order. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The same finite probability measure for diagonal data and ordered eigenvalue arrays. -/
def finiteVectorSpectralMeasure {n : ℕ} (v : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (v i)

theorem isProbabilityMeasure_finiteVectorSpectralMeasure {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    IsProbabilityMeasure (finiteVectorSpectralMeasure v) := by
  refine ⟨?_⟩
  rw [finiteVectorSpectralMeasure,Measure.smul_apply,smul_eq_mul,← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

theorem integral_finiteVectorSpectralMeasure {n : ℕ} (v : Fin n → ℝ)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (f : ℝ → B) :
    (∫ E, f E ∂finiteVectorSpectralMeasure v) = (n : ℝ)⁻¹ • ∑ i, f (v i) := by
  classical
  have hInt (i : Fin n) : Integrable f (Measure.dirac (v i)) := integrable_dirac (by simp)
  rw [finiteVectorSpectralMeasure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => hInt i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_dirac f (v i)

theorem spectralMeasureStieltjes_finiteVector_eq_stieltjesVector {n : ℕ} (v : Fin n → ℝ) (z : ℂ) :
    spectralMeasureStieltjes (finiteVectorSpectralMeasure v) z = stieltjesVector v z := by
  rw [spectralMeasureStieltjes,integral_finiteVectorSpectralMeasure,stieltjesVector,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

/-- The rank count of any Borel set, with multiplicities. -/
def finiteVectorSpectralCount {n : ℕ} (v : Fin n → ℝ) (s : Set ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v i ∈ s).card

theorem finiteVectorSpectralMeasure_real_apply {n : ℕ} (v : Fin n → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (finiteVectorSpectralMeasure v).real s = (n : ℝ)⁻¹ * (finiteVectorSpectralCount v s : ℝ) := by
  classical
  have hCount : (∑ i : Fin n, Measure.dirac (v i)) s =
      ((Finset.univ.filter fun i : Fin n => v i ∈ s).card : ℝ≥0∞) := by
    rw [← Measure.sum_fintype,Measure.sum_apply _ hs,tsum_fintype,Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hi : v i ∈ s <;> simp [hi]
  rw [finiteVectorSpectralCount,Measure.real,finiteVectorSpectralMeasure,Measure.smul_apply,smul_eq_mul,hCount,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast]

end LevyProbe
