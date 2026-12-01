module

public import Gaussian.GOEEmpiricalSpectralMeasure
public import Gaussian.GOELoopWeightedStieltjes
public import Gaussian.GOEShiftVarianceMain
import Gaussian.Subordination

/-! Representing the normalized GOE trace statistics by their spectral laws. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

theorem traceResolvent_eq_integral_empiricalPole {n : ℕ} (w : UpperEntries n) (E η : ℝ) :
    traceResolvent w E η =
      ∫ x, helfferScalarResolvent x E η ∂empiricalSpectralMeasure w := by
  rw [traceResolvent_eq_stieltjesVector, integral_empiricalSpectralMeasure, Complex.real_smul]
  simp only [stieltjesVector, helfferScalarResolvent, Fintype.card_fin, sub_add_eq_sub_sub,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

theorem normalizedResolventSquareTrace_eq_integral_empiricalPoleSq {n : ℕ}
    (w : UpperEntries n) (E η : ℝ) :
    normalizedResolventSquareTrace w E η =
      ∫ x, helfferScalarResolvent x E η ^ 2 ∂empiricalSpectralMeasure w := by
  rw [normalizedResolventSquareTrace_eq_sum, integral_empiricalSpectralMeasure, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

theorem weightedEmpiricalStieltjes_eq_integral_empiricalWeightedPole {n : ℕ}
    (g : ℝ → ℂ) (w : UpperEntries n) (E η : ℝ) :
    weightedEmpiricalStieltjes g w E η =
      ∫ x, g x * helfferScalarResolvent x E η ∂empiricalSpectralMeasure w := by
  rw [weightedEmpiricalStieltjes, integral_empiricalSpectralMeasure, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

theorem goeSemicircleStieltjes_eq_integral_semicirclePole (E η : ℝ) :
    goeSemicircleStieltjes E η = ∫ x, helfferScalarResolvent x E η ∂goeSemicircleMeasure := by
  rw [integral_goeSemicircleMeasure]
  rfl

/-- The normalized semicircle comparison for the square of the pole. -/
def goeSemicirclePoleSq (E η : ℝ) : ℂ :=
  ∫ x, helfferScalarResolvent x E η ^ 2 ∂goeSemicircleMeasure

theorem goeSemicircleWeightedStieltjes_eq_integral_semicircleWeightedPole
    (f : ℝ → ℝ) (E η : ℝ) :
    goeSemicircleWeightedStieltjes f E η =
      ∫ x, Complex.ofReal (deriv f x) * helfferScalarResolvent x E η ∂goeSemicircleMeasure := by
  rw [goeSemicircleWeightedStieltjes, integral_goeSemicircleMeasure]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc]

theorem measurable_traceResolvent_of_spectral (n : ℕ) (E η : ℝ) :
    Measurable (fun w : UpperEntries n => traceResolvent w E η) := by
  have hp : Measurable (fun x : ℝ => helfferScalarResolvent x E η) := by
    unfold helfferScalarResolvent
    fun_prop
  simp_rw [traceResolvent_eq_integral_empiricalPole, integral_empiricalSpectralMeasure,
    Complex.real_smul]
  exact (Finset.measurable_sum _ fun i _ => hp.comp (measurable_eigenvalue i)).const_mul _

theorem measurable_normalizedResolventSquareTrace (n : ℕ) (E η : ℝ) :
    Measurable (fun w : UpperEntries n => normalizedResolventSquareTrace w E η) := by
  have hp : Measurable (fun x : ℝ => helfferScalarResolvent x E η) := by
    unfold helfferScalarResolvent
    fun_prop
  simp_rw [normalizedResolventSquareTrace_eq_sum]
  exact (Finset.measurable_sum _ fun i _ => (hp.comp (measurable_eigenvalue i)).pow_const 2).div_const _

end LevyProbe
