module

public import Gaussian.GOEEigenvalueExpansion
public import Gaussian.DysonLogPredictableTrace

/-! Measurable, continuously varying rank tests for the real Dyson drivers. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Rigidity Set
open scoped BigOperators RealInnerProductSpace Matrix

namespace LevyProbe

/-- The measurable orthogonal frame used to select ordered real Dyson noise. -/
def ascendingGOEFrame (n : ℕ) : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ :=
  (exists_measurable_orthogonalConjugation_ascending n).choose

theorem measurable_ascendingGOEFrame (n : ℕ) : Measurable (ascendingGOEFrame n) :=
  (exists_measurable_orthogonalConjugation_ascending n).choose_spec.1

private theorem ascendingGOEFrame_diagonalizes {n : ℕ} (x : UpperEntries n) :
    orthogonalConjugation (ascendingGOEFrame n x) (diagonalEntries (ascendingGOEEigenvalue x)) = x :=
  (exists_measurable_orthogonalConjugation_ascending n).choose_spec.2 x

/-- `universalityperturbation2`: the unit Hilbert–Schmidt trace test that extracts
a diagonal noise coordinate in a Borel ordered eigenframe. -/
def ascendingGOERankTest {n : ℕ} (i : Fin n) (x : UpperEntries n) : Herm ℝ n :=
  dysonLogLinearTest (ascendingGOEFrame n x) (Pi.single i 1)

theorem measurable_ascendingGOERankTest {n : ℕ} (i : Fin n) :
    Measurable (ascendingGOERankTest i) := by
  exact measurable_dysonLogLinearTest (measurable_ascendingGOEFrame n) measurable_const

/-- `universalityperturbation2`: the rank tests are orthonormal, including for the
chosen frame at a repeated eigenvalue. -/
theorem inner_ascendingGOERankTest {n : ℕ} (x : UpperEntries n) (i j : Fin n) :
    inner ℝ (ascendingGOERankTest i x) (ascendingGOERankTest j x) =
      if i = j then 1 else 0 := by
  unfold ascendingGOERankTest
  change inner ℝ (dysonLogLinearTest (ascendingGOEFrame n x) (Pi.single i 1))
    (Herm.ofPair (orthogonalConjugation (ascendingGOEFrame n x) (diagonalEntries (Pi.single j 1)))) = _
  rw [inner_dysonLogLinearTest_eq, ContinuousLinearEquiv.symm_apply_apply, symmetricFill_diagonalEntries]
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

theorem norm_ascendingGOERankTest {n : ℕ} (i : Fin n) (x : UpperEntries n) :
    ‖ascendingGOERankTest i x‖ = 1 := by
  have h := inner_ascendingGOERankTest x i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  nlinarith [norm_nonneg (ascendingGOERankTest i x)]

/-- `universalityperturbation2`: on the simple-spectrum region, the trace test
is the basis-independent polynomial spectral projector. -/
theorem ascendingGOERankTest_eq_projector {n : ℕ} (i : Fin n) {x : UpperEntries n}
    (hx : StrictMono (ascendingGOEEigenvalue x)) :
    ascendingGOERankTest i x =
      Herm.ofPair (fun q : UpperIndex n => ascendingGOESpectralProjector x i q.val.1 q.val.2) := by
  unfold ascendingGOERankTest dysonLogLinearTest
  congr 1
  funext q
  rw [orthogonalConjugation_apply, symmetricFill_diagonalEntries,
    ascendingGOESpectralProjector_eq_frame hx (ascendingGOEFrame n x)
      (ascendingGOEFrame_diagonalizes x)]

private theorem continuous_realHermOfUpperEntries (n : ℕ) :
    Continuous (Herm.ofPair : UpperEntries n → Herm ℝ n) := by
  have hFill (x : UpperEntries n) : Rigidity.toMatrix x = symmetricFill x := by
    rw [← Herm.toMatrix_ofPair]
    exact toMatrix_ofPair_real_eq_symmetricFill x
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)) _
  by_cases h : q.2.2 = 0
  · simp only [h, ↓reduceIte, hFill]
    exact RCLike.continuous_re.comp (continuous_apply (⟨(min q.1 q.2.1, max q.1 q.2.1),
      min_le_max⟩ : UpperIndex n))
  · simp only [h, ↓reduceIte, hFill]
    exact RCLike.continuous_im.comp (continuous_apply (⟨(min q.1 q.2.1, max q.1 q.2.1),
      min_le_max⟩ : UpperIndex n))

/-- `universalityperturbation2`: the unit trace tests are continuous in matrix data
as long as the ordered spectrum stays simple. -/
theorem continuousOn_ascendingGOERankTest {n : ℕ} (i : Fin n) :
    ContinuousOn (ascendingGOERankTest i) {x | StrictMono (ascendingGOEEigenvalue x)} := by
  let p (x : UpperEntries n) (q : UpperIndex n) := ascendingGOESpectralProjector x i q.val.1 q.val.2
  have hp : ContinuousOn p {x | StrictMono (ascendingGOEEigenvalue x)} :=
    continuousOn_pi.2 fun q =>
      (continuous_apply q.val.2).comp_continuousOn
        ((continuous_apply q.val.1).comp_continuousOn (continuousOn_ascendingGOESpectralProjector i))
  exact ((continuous_realHermOfUpperEntries n).comp_continuousOn hp).congr
    fun _ hx => ascendingGOERankTest_eq_projector i hx

theorem inner_ascendingGOERankTest_eq_chosenDiagonal {n : ℕ} (i : Fin n)
    (x w : UpperEntries n) :
    inner ℝ (ascendingGOERankTest i x) (Herm.ofPair w) =
      symmetricFill ((orthogonalConjugation (ascendingGOEFrame n x)).symm w) i i := by
  rw [ascendingGOERankTest, inner_dysonLogLinearTest_eq]
  simp [Pi.single_apply]

/-- The same trace test extracts the coordinate from any ordered frame when the
spectrum is simple. -/
theorem inner_ascendingGOERankTest_eq_rotatedDiagonal {n : ℕ} (i : Fin n)
    {x : UpperEntries n} (hx : StrictMono (ascendingGOEEigenvalue x))
    (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    (w : UpperEntries n) :
    inner ℝ (ascendingGOERankTest i x) (Herm.ofPair w) =
      symmetricFill ((orthogonalConjugation U).symm w) i i := by
  have hEq : ascendingGOERankTest i x = dysonLogLinearTest U (Pi.single i 1) := by
    rw [ascendingGOERankTest_eq_projector i hx]
    unfold dysonLogLinearTest
    congr 1
    funext q
    rw [orthogonalConjugation_apply, symmetricFill_diagonalEntries,
      ascendingGOESpectralProjector_eq_frame hx U hU]
  rw [hEq, inner_dysonLogLinearTest_eq]
  simp [Pi.single_apply]

end LevyProbe
