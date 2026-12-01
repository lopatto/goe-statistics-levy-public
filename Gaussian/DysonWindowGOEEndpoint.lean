module

public import Gaussian.DysonWindowIndependentStart
public import Gaussian.GOESpectralProjectorNoise
public import Gaussian.DysonOUForward
import Mathlib.MeasureTheory.Measure.Prod

/-! The GOE comparison path has the exact dilated GOE spectrum at each deterministic time. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- Diagonalizing the initial matrix in ascending order preserves the entire Gaussian endpoint
spectral law. -/
theorem gaussianFrom_ascendingDiagonal_map_ascendingGOEEigenvalue {n : ℕ}
    (x : UpperEntries n) (t : ℝ) :
    (gaussianFrom (diagonalEntries (ascendingGOEEigenvalue x)) t).map ascendingGOEEigenvalue =
      (gaussianFrom x t).map ascendingGOEEigenvalue := by
  let U := ascendingGOEFrame n x
  let d := diagonalEntries (ascendingGOEEigenvalue x)
  have hDiag : orthogonalConjugation U d = x :=
    (Classical.choose_spec (exists_measurable_orthogonalConjugation_ascending n)).2 x
  have hMap := gaussianFrom_map_orthogonalConjugation U d t
  rw [hDiag] at hMap
  rw [← hMap, Measure.map_map (continuous_ascendingGOEEigenvalues n).measurable
    (orthogonalConjugation U).continuous.measurable]
  congr 1
  funext z
  exact (ascendingGOEEigenvalue_orthogonalConjugation U z).symm

/-- A matrix start and its ordered diagonal have the same mixed Gaussian endpoint spectrum.
The initial law may be arbitrary. -/
theorem map_diagonalGaussianSpectrum_eq_gaussianMixture {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ] (t : ℝ) :
    (((μ.map ascendingGOEEigenvalue).prod (goe n)).map
      (fun p : (Fin n → ℝ) × UpperEntries n =>
        ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t • p.2))) =
      (gaussianMixture μ t).map ascendingGOEEigenvalue := by
  let N (p : (Fin n → ℝ) × UpperEntries n) :=
    ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t • p.2)
  let F (p : UpperEntries n × UpperEntries n) := N (ascendingGOEEigenvalue p.1,p.2)
  let G (p : UpperEntries n × UpperEntries n) := ascendingGOEEigenvalue (addGaussian t p)
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hDiag : Measurable (diagonalEntries (n:=n)) := by
    apply Measurable.of_eval
    intro q
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hS : Measurable (fun ξ : UpperEntries n => Real.sqrt t • ξ)  := by
    apply Measurable.of_eval
    intro q
    exact (measurable_pi_apply q).const_mul _
  have hN : Measurable N := hEig.comp ((hDiag.comp measurable_fst).add (hS.comp measurable_snd))
  have hF : Measurable F := hN.comp ((hEig.comp measurable_fst).prodMk measurable_snd)
  have hAddGaussian : Measurable (addGaussian (n:=n) t) := measurable_fst.add (hS.comp measurable_snd)
  have hG : Measurable G := hEig.comp hAddGaussian
  change (((μ.map ascendingGOEEigenvalue).prod (goe n)).map N) =
    (((μ.prod (goe n)).map (addGaussian t)).map ascendingGOEEigenvalue)
  have hProd := Measure.map_prod_map μ (goe n) hEig measurable_id
  rw [Measure.map_id] at hProd
  rw [hProd, Measure.map_map hN (hEig.prodMap measurable_id), Measure.map_map hEig hAddGaussian]
  change (μ.prod (goe n)).map F = (μ.prod (goe n)).map G
  ext R hR
  rw [Measure.map_apply hF hR, Measure.map_apply hG hR,
    Measure.prod_apply (hR.preimage hF), Measure.prod_apply (hR.preimage hG)]
  apply lintegral_congr
  intro x
  let J (ξ : UpperEntries n) := diagonalEntries (ascendingGOEEigenvalue x) + Real.sqrt t • ξ
  let K (ξ : UpperEntries n) := x + Real.sqrt t • ξ
  have hJ : Measurable J := measurable_const.add hS
  have hK : Measurable K := measurable_const.add hS
  change (goe n) ((ascendingGOEEigenvalue ∘ J) ⁻¹' R) =
    (goe n) ((ascendingGOEEigenvalue ∘ K) ⁻¹' R)
  rw [← Measure.map_apply (hEig.comp hJ) hR, ← Measure.map_apply (hEig.comp hK) hR,
    ← Measure.map_map hEig hJ, ← Measure.map_map hEig hK]
  exact congrArg (fun ν : Measure (Fin n → ℝ) => ν R)
    (gaussianFrom_ascendingDiagonal_map_ascendingGOEEigenvalue x t)

/-- The normalized GOE has simple spectrum almost surely. -/
theorem goe_ae_strictMono_ascendingGOEEigenvalue (n : ℕ) :
    ∀ᵐ x ∂(goe n), StrictMono (ascendingGOEEigenvalue x) := by
  have h : gaussianFrom (0 : UpperEntries n) 1 = goe n := by
    change (goe n).map (fun ξ : UpperEntries n => 0 + Real.sqrt 1 • ξ) = goe n
    simp
  rw [← h]
  exact gaussianFrom_ae_strictMono_ascendingGOEEigenvalue 0 (by norm_num)

end LevyProbe
