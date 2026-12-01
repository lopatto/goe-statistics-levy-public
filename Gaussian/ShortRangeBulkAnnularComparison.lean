module

public import Gaussian.ShortRangeAnnularIndices
public import Gaussian.ShortRangeAnnularDrift
public import Gaussian.ShortRangeContinuumGeneratorComparison
public import Gaussian.ShortRangeEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete generator and drift comparison for an actual particle row in the bulk. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the inverse gap for label offsets
strictly between the inner cutoff and the outside of the annulus. -/
def shortRangeAnnularInvGap {n : ℕ} (z : Fin n → ℝ) (inner count : ℕ) (i j : Fin n) : ℝ :=
  if inner < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ inner + count then
    (z i - z j)⁻¹ else 0

/-- `universalityperturbation2`: bulk flat-grid rigidity gives both the
sampled generator error and the signed drift error for the finite
index annulus, at the physical mesh. The kernel is normalized so that
`density * mesh = 1 / N` in the particle application. -/
theorem shortRange_bulk_annular_comparison {n : ℕ} (z : Fin n → ℝ) (i : Fin n)
    (inner count : ℕ) (hInner : 0 < inner) (hLeft : inner + count ≤ i.val)
    (hRight : i.val + (inner + count) < n) (left : ℝ) {mesh density rigidity : ℝ}
    (hMesh : 0 < mesh) (hDensity : 0 ≤ density) (hRigidity : 0 ≤ rigidity)
    (hSmall : 2 * rigidity ≤ (inner : ℝ) * mesh / 2)
    (hRigid : ∀ j : Fin n, Nat.dist i.val j.val ≤ inner + count →
      |z j - flatParticleGrid left mesh j| ≤ rigidity)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M₁ M₂ : ℝ}
    (hD₁ : ∀ x, |deriv f x| ≤ M₁) (hD₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) :
    let a := (inner : ℝ) * mesh
    let b := a + (count : ℝ) * mesh
    let A := shortRangeAnnularInvGap z inner count
    |density * mesh * shortRangeGenerator (fun j k => (A j k)^2) (fun j => f (z j)) i -
        truncatedCauchySymmetricGenerator density b f (z i)| ≤
      density * (2 * ((12 * M₁ * (2 * rigidity) + 3 * M₁ * mesh) / a) + 2 * M₂ * a) ∧
    |density * mesh * (∑ j, A i j)| ≤ density * (4 * (2 * rigidity) / a) := by
  let plus (j : ℕ) : Fin n := if hj : j < count then ⟨i.val + (inner + (j + 1)), by omega⟩ else i
  let minus (j : ℕ) : Fin n := if j < count then ⟨i.val - (inner + (j + 1)), (Nat.sub_le _ _).trans_lt i.isLt⟩ else i
  have hPlus (j : ℕ) (hj : j < count) : (plus j).val = i.val + (inner + (j + 1)) := by
    simp [plus, hj]
  have hMinus (j : ℕ) (hj : j < count) : (minus j).val = i.val - (inner + (j + 1)) := by
    simp [minus, hj]
  let p (j : ℕ) := z (plus j) - z i
  let q (j : ℕ) := z i - z (minus j)
  let r (j : ℕ) := ((inner + (j + 1) : ℕ) : ℝ) * mesh
  let F (j : Fin n) := ((z i - z j)⁻¹)^2 * (f (z j) - f (z i))
  let A := shortRangeAnnularInvGap z inner count
  have hi := hRigid i (by simp)
  have hShiftPlus (j : ℕ) (hj : j < count) : |p j - r j| ≤ 2 * rigidity := by
    have hOrder : i.val ≤ (plus j).val := by rw [hPlus j hj]; omega
    have hDist : Nat.dist i.val (plus j).val ≤ inner + count := by
      rw [Nat.dist_eq_sub_of_le hOrder, hPlus j hj]
      omega
    exact (abs_oriented_gap_sub_flat_le left mesh z (hPlus j hj)).trans (by
      have := hRigid (plus j) hDist
      linarith only [hi, this])
  have hShiftMinus (j : ℕ) (hj : j < count) : |q j - r j| ≤ 2 * rigidity := by
    have hOrder : (minus j).val ≤ i.val := by rw [hMinus j hj]; omega
    have hDist : Nat.dist i.val (minus j).val ≤ inner + count := by
      rw [Nat.dist_eq_sub_of_le_right hOrder, hMinus j hj]
      omega
    have hLabel : i.val = (minus j).val + (inner + (j + 1)) := by rw [hMinus j hj]; omega
    exact (abs_oriented_gap_sub_flat_le left mesh z hLabel).trans (by
      have := hRigid (minus j) hDist
      linarith only [hi, this])
  have hGrid (j : ℕ) : r j = (inner : ℝ) * mesh + ((j + 1 : ℕ) : ℝ) * mesh := by
    simp only [r, Nat.cast_add, add_mul]
  have hGenerator := abs_shortRangeAnnularGrid_sub_symmetricGenerator_le hf (z i) hMesh
    (mul_nonneg (by norm_num) hRigidity) hDensity inner count hInner hSmall hD₁ hD₂ p q
    (fun j hj => hGrid j ▸ hShiftPlus j hj) (fun j hj => hGrid j ▸ hShiftMinus j hj)
  have hDrift := abs_shortRangeAnnularDrift_le hMesh (mul_nonneg (by norm_num) hRigidity)
    inner count hInner hSmall p q hShiftPlus hShiftMinus
  have hGenEquation : shortRangeGenerator (fun j k => (A j k)^2) (fun j => f (z j)) i =
      ∑ j ∈ Finset.range count,
        ((f (z i + p j) - f (z i)) / (p j)^2 + (f (z i - q j) - f (z i)) / (q j)^2) := by
    have hRestrict : shortRangeGenerator (fun j k => (A j k)^2) (fun j => f (z j)) i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n =>
          inner < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ inner + count), F j := by
      simp only [shortRangeGenerator, A, shortRangeAnnularInvGap, Finset.sum_filter, F]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    rw [hRestrict, sum_shortRangeAnnulus_eq_pair_sum i inner count hLeft plus minus hPlus hMinus F]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, div_eq_mul_inv, inv_pow]
    rw [show z i + p j = z (plus j) by dsimp [p]; ring,
      show z i - q j = z (minus j) by dsimp [q]; ring,
      show p j = -(z i - z (plus j)) by dsimp [p]; ring, neg_sq]
    simp only [q]
    ring
  have hDriftEquation : (∑ j, A i j) = ∑ j ∈ Finset.range count, ((q j)⁻¹ - (p j)⁻¹) := by
    rw [show (∑ j, A i j) = (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
      inner < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ inner + count), (z i - z j)⁻¹) by
        simp only [A, shortRangeAnnularInvGap, Finset.sum_filter],
      sum_shortRangeAnnulus_eq_pair_sum i inner count hLeft plus minus hPlus hMinus (fun j => (z i - z j)⁻¹)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show z i - z (plus j) = -(p j) by dsimp [p]; ring, inv_neg]
    simp only [q, sub_eq_add_neg, add_comm]
  constructor
  · rw [hGenEquation]
    exact hGenerator
  · rw [hDriftEquation, mul_assoc, abs_mul, abs_of_nonneg hDensity]
    exact mul_le_mul_of_nonneg_left hDrift hDensity

end LevyProbe
