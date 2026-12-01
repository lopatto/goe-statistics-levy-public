module

public import Gaussian.ResolventConjugation
import Gaussian.SubordinatePoint

/-! The isotropic statement for diagonal starts gives the original deterministic-start statement. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem sum_directionalResolvent_eq_weightedPowers {n : ℕ} (x : UpperEntries n)
    (E η : ℝ) (q : Fin n → ℝ) :
    directionalResolvent x E η q =
      ∑ k, (((∑ i, q i*(symmetricFill_isHermitian x).eigenvectorBasis k i)^2 : ℝ):ℂ) *
        ((eigenvalue x k:ℂ)-(E:ℂ)-(η:ℂ)*Complex.I)⁻¹ := by
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  let w (k : Fin n) := ((eigenvalue x k:ℂ)-(E:ℂ)-(η:ℂ)*Complex.I)⁻¹
  let t (k i : Fin n) := ((q i*b k i : ℝ):ℂ)
  have hA : directionalResolvent x E η q = ∑ i, ∑ j, ∑ k, t k i*t k j*w k := by
    unfold directionalResolvent resolventEntry
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [t,w,b,Complex.ofReal_mul,div_eq_mul_inv]
    ring
  rw [hA]
  calc
    _ = ∑ i, ∑ k, ∑ j, t k i*t k j*w k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, t k i*t k j*w k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have h : (∑ i, t k i) = ((∑ i, q i*b k i : ℝ):ℂ) := (Complex.ofReal_sum _ _).symm
      change (∑ i, ∑ j, t k i*t k j*w k) = (((∑ i, q i*b k i)^2:ℝ):ℂ)*w k
      rw [Complex.ofReal_pow,← h,pow_two]
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm

/-- The deterministic comparison form is the actual initial directional
resolvent evaluated at the physical characteristic. -/
theorem comparisonQuadraticForm_eq_directionalCharacteristic {n : ℕ} (x : UpperEntries n)
    (s E η : ℝ) (q : Fin n → ℝ) :
    let w := subordinatePoint x s E η
    comparisonQuadraticForm x s E η q = directionalResolvent x w.re w.im q := by
  intro w
  rw [sum_directionalResolvent_eq_weightedPowers]
  unfold comparisonQuadraticForm comparisonDenominator
  refine Finset.sum_congr rfl fun k _ => ?_
  have hRight : (eigenvalue x k:ℂ)-(w.re:ℂ)-(w.im:ℂ)*Complex.I = (eigenvalue x k:ℂ)-w := by
    rw [← sub_add_eq_sub_sub,Complex.re_add_im]
  have hLeft : (eigenvalue x k:ℂ)-(E:ℂ)-Complex.I*(η:ℂ)-(s:ℂ)*freeStieltjes x s E η =
      (eigenvalue x k:ℂ)-w := by dsimp [w,subordinatePoint]; ring
  rw [hRight,hLeft]

/-- `gijt1`: the original deterministic comparison form is the comparison
form in the diagonal frame with the pulled-back direction. -/
theorem comparisonQuadraticForm_diagonalEigenvalues {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (q : Fin n → ℝ) :
    let d := diagonalEntries (eigenvalue x)
    let U := (symmetricFill_isHermitian x).eigenvectorUnitary
    comparisonQuadraticForm x s E η q = comparisonQuadraticForm d s E η (orthogonalDirection U q) := by
  intro d U
  rw [comparisonQuadraticForm_eq_directionalCharacteristic,comparisonQuadraticForm_eq_directionalCharacteristic]
  rw [show subordinatePoint d s E η = subordinatePoint x s E η from subordinatePoint_diagonalEigenvalues hn x hs hη]
  let w := subordinatePoint x s E η
  have hw : 0 < w.im := by
    change 0 < (subordinatePoint x s E η).im
    rw [subordinatePoint_im]
    exact add_pos_of_pos_of_nonneg hη (mul_nonneg hs (freeStieltjes_isSubordination hn x hs hη).1.le)
  rw [← directionalResolvent_orthogonalConjugation U d w.re w.im hw.ne',
    show orthogonalConjugation U d = x from orthogonalConjugation_diagonalEigenvalues x]

/-- Common spectral event used to transport the fixed-direction Gaussian estimate. -/
def isotropicDeviationSet {n : ℕ} (x : UpperEntries n) (s : ℝ) (K : Set ℝ)
    (low high : ℝ) (q : Fin n → ℝ) (threshold : ℝ → ℝ) : Set (UpperEntries n) :=
  {y | ∃ E η, InRectangle K low high E η ∧
    threshold η*(comparisonQuadraticForm x s E η q).im <
      ‖directionalResolvent y E η q-comparisonQuadraticForm x s E η q‖}

private theorem isOpen_isotropicDeviationSet {n : ℕ} (x : UpperEntries n) (s : ℝ) (K : Set ℝ)
    (low high : ℝ) (q : Fin n → ℝ) (threshold : ℝ → ℝ) :
    IsOpen (isotropicDeviationSet x s K low high q threshold) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨E,η,hη,hy⟩
  have hc : Continuous (fun v : UpperEntries n =>
      ‖directionalResolvent v E η q-comparisonQuadraticForm x s E η q‖) := by
    apply Continuous.norm (Continuous.sub _ continuous_const)
    unfold directionalResolvent
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_resolventEntry i j E η hη.2.1.ne').const_mul (q i : ℂ)).mul_const (q j : ℂ)
  refine mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds hy) ?_
  exact fun v hv => ⟨E,η,hη,hv⟩

/-- `gijt1`: the exact simultaneous fixed-direction event has the same
probability for a general regular start and for its diagonalization. -/
theorem measureReal_isotropicDeviation_diagonalEigenvalues {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s : ℝ} (hs : 0 ≤ s) (K : Set ℝ) (low high : ℝ)
    (q : Fin n → ℝ) (threshold : ℝ → ℝ) :
    let d := diagonalEntries (eigenvalue x)
    let U := (symmetricFill_isHermitian x).eigenvectorUnitary
    (gaussianFrom x s).real (isotropicDeviationSet x s K low high q threshold) =
      (gaussianFrom d s).real (isotropicDeviationSet d s K low high (orthogonalDirection U q) threshold) := by
  intro d U
  have hx : orthogonalConjugation U d = x := orthogonalConjugation_diagonalEigenvalues x
  have hlaw := gaussianFrom_map_orthogonalConjugation U d s
  rw [hx] at hlaw
  rw [← hlaw,map_measureReal_apply (orthogonalConjugation U).continuous.measurable
    (isOpen_isotropicDeviationSet x s K low high q threshold).measurableSet]
  congr 1
  ext v
  change (∃ E η, InRectangle K low high E η ∧
    threshold η*(comparisonQuadraticForm x s E η q).im <
      ‖directionalResolvent (orthogonalConjugation U v) E η q-comparisonQuadraticForm x s E η q‖) ↔ _
  apply exists_congr fun E => exists_congr fun η => ?_
  apply and_congr_right
  intro hη
  rw [directionalResolvent_orthogonalConjugation U v E η hη.2.1.ne' q,
    comparisonQuadraticForm_diagonalEigenvalues hn x hs hη.2.1 q]

end LevyProbe
