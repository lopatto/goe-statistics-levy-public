module

public import Gaussian.IsotropicBasisTransport
public import Gaussian.WeightedPoleVariation

/-! From nearby spectral mesh points to the actual and comparison directional resolvents. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The spectral weights for a real direction are squares of its basis coefficients. -/
def directionalSpectralWeight {n : ℕ} (x : UpperEntries n) (q : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ i, q i * (symmetricFill_isHermitian x).eigenvectorBasis k i)^2

theorem directionalSpectralWeight_nonneg {n : ℕ} (x : UpperEntries n)
    (q : Fin n → ℝ) (k : Fin n) : 0 ≤ directionalSpectralWeight x q k :=
  sq_nonneg _

/-- The deterministic comparison uses the finite positive Stieltjes sum at the
physical characteristic. -/
theorem comparisonQuadraticForm_eq_weightedPoleSum {n : ℕ} (x : UpperEntries n)
    (s E η : ℝ) (q : Fin n → ℝ) :
    comparisonQuadraticForm x s E η q =
      weightedPoleSum (eigenvalue x) (directionalSpectralWeight x q) (subordinatePoint x s E η) := by
  unfold comparisonQuadraticForm weightedPoleSum directionalSpectralWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold comparisonDenominator inversePole subordinatePoint
  congr 2
  ring

/-- The actual directional resolvent is the finite positive Stieltjes sum
with the squared real spectral overlaps. -/
theorem directionalResolvent_eq_weightedPoleSum {n : ℕ} (x : UpperEntries n)
    (E η : ℝ) (q : Fin n → ℝ) :
    directionalResolvent x E η q =
      weightedPoleSum (eigenvalue x) (directionalSpectralWeight x q) ((E : ℂ) + (η : ℂ)*Complex.I) := by
  have hw : subordinatePoint x 0 E η = (E : ℂ) + (η : ℂ)*Complex.I := by simp [subordinatePoint]
  have h := comparisonQuadraticForm_eq_directionalCharacteristic x 0 E η q
  change comparisonQuadraticForm x 0 E η q =
    directionalResolvent x (subordinatePoint x 0 E η).re (subordinatePoint x 0 E η).im q at h
  rw [hw] at h
  simp at h
  rw [← h, comparisonQuadraticForm_eq_weightedPoleSum, hw]

/-- A relative directional estimate at a nearby mesh point extends to the
actual spectral parameter and its physical characteristic. -/
theorem norm_directionalResolvent_sub_comparisonQuadraticForm_of_nearby_mesh {n : ℕ}
    (u y : UpperEntries n) (s E η E' η' : ℝ) (q : Fin n → ℝ)
    (hη' : 0 < η') {ε : ℝ} (hε : 0 ≤ ε) :
    let z : ℂ := (E : ℂ) + (η : ℂ)*Complex.I
    let z' : ℂ := (E' : ℂ) + (η' : ℂ)*Complex.I
    let w := subordinatePoint u s E η
    let w' := subordinatePoint u s E' η'
    0 < w'.im → ‖z-z'‖ ≤ η'/2 → ‖w-w'‖ ≤ w'.im/4 →
    ‖directionalResolvent y E' η' q - comparisonQuadraticForm u s E' η' q‖ ≤
      ε * (comparisonQuadraticForm u s E' η' q).im →
    ‖directionalResolvent y E η q - comparisonQuadraticForm u s E η q‖ ≤
      2 * (ε + (2*‖z-z'‖/η')*(1+ε) + 2*‖w-w'‖/w'.im) *
        (comparisonQuadraticForm u s E η q).im := by
  intro z z' w w' hw hz hClose hMesh
  have hz' : z'.im = η' := by simp [z']
  simp_rw [directionalResolvent_eq_weightedPoleSum, comparisonQuadraticForm_eq_weightedPoleSum] at hMesh ⊢
  have h := norm_weightedPoleSum_sub_of_nearby_mesh
    (eigenvalue y) (directionalSpectralWeight y q)
    (eigenvalue u) (directionalSpectralWeight u q)
    (directionalSpectralWeight_nonneg y q) (directionalSpectralWeight_nonneg u q)
    (z := z) (z' := z') (w := w) (w' := w') (hz'.symm ▸ hη') hw
    (hz'.symm ▸ hz) hClose hε hMesh
  rw [hz'] at h
  exact h

end LevyProbe
