module

public import Limiting.AngularDiagonalConcentration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Homogeneity returns the normalized resolvent estimate to its original height scale. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- A positive scale in the resolvent coefficient acts homogeneously on both components. -/
theorem angularWeightedProfilePair_scale {p r c : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hs : 0 < r + p - 1) (hc : 0 < c) (x : AngularHalfPlane) :
    angularWeightedProfilePair hp hp₁ hr hs
      ⟨(c : ℂ) * (x : ℂ), by rw [Complex.re_ofReal_mul]; exact mul_nonneg hc.le x.property⟩ =
      ((c ^ p : ℝ) : ℂ) • angularWeightedProfilePair hp hp₁ hr hs x := by
  have hC : (c : ℂ) * ((c ^ (p - 1) : ℝ) : ℂ) = ((c ^ p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    calc
      _ = c ^ (1 : ℝ) * c ^ (p - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hc]; congr 1; ring
  apply Prod.ext
  · ext u
    change angularPowerProfile p ((c : ℂ) * (x : ℂ)) (u : ℝ) =
      ((c ^ p : ℝ) : ℂ) * angularPowerProfile p (x : ℂ) (u : ℝ)
    simp only [angularPowerProfile, angularPairing_real_mul_left, cpow_nonneg_real_mul hc.le]
  · ext u
    change angularWeightedPowerDerivative p r ((c : ℂ) * (x : ℂ)) (u : ℝ) =
      ((c ^ p : ℝ) : ℂ) * angularWeightedPowerDerivative p r (x : ℂ) (u : ℝ)
    have hS : angularWeightedPowerDerivative p r ((c : ℂ) * (x : ℂ)) (u : ℝ) =
        ((c : ℂ) * ((c ^ (p - 1) : ℝ) : ℂ)) * angularWeightedPowerDerivative p r (x : ℂ) (u : ℝ) := by
      simp only [angularWeightedPowerDerivative, angularPowerDerivative, Complex.im_ofReal_mul,
        angularPairing_real_mul_left, cpow_nonneg_real_mul hc.le]
      push_cast
      ring
    rw [hS, hC]

/-- The rotated diagonal at the original resolvent scale. -/
def unscaledAngularDiagonalCoefficient {n : ℕ} (E η : ℝ) (hη : 0 < η)
    (j : Fin n) (x : UpperEntries n) : AngularHalfPlane :=
  ⟨-Complex.I * diagonalResolvent x j E η, by
    simpa [neg_mul, Complex.mul_re, Complex.mul_im] using (diagonalResolvent_im_pos x j E η hη).le⟩

/-- The average tested against the original, unscaled angular moments. -/
def unscaledAngularDiagonalAverage {n : ℕ} {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s)
    (E η : ℝ) (hη : 0 < η) (x : UpperEntries n) : AngularProfilePair :=
  angularWeightedAverage n (fun j => angularWeightedProfilePair (r := 1 - p + s) hp hp₁
    (by linarith) (by linarith) (unscaledAngularDiagonalCoefficient E η hη j x)) (fun _ : Fin n => 1)

theorem angularDiagonalAverage_eq_scale_unscaled {n : ℕ} {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η) (x : UpperEntries n) :
    angularDiagonalAverage hp hp₁ hs E η hη 0 le_rfl x =
      ((η ^ p : ℝ) : ℂ) • unscaledAngularDiagonalAverage hp hp₁ hs E η hη x := by
  let r := 1 - p + s
  let P := angularWeightedProfilePair (r := r) hp hp₁ (by dsimp [r]; linarith) (by dsimp [r]; linarith)
  let U (j : Fin n) := unscaledAngularDiagonalCoefficient E η hη j x
  have hScale (j : Fin n) : P (angularDiagonalCoefficient E η hη 0 le_rfl j x) =
      ((η ^ p : ℝ) : ℂ) • P (U j) := by
    have hEq : (angularDiagonalCoefficient E η hη 0 le_rfl j x : ℂ) = (η : ℂ) * (U j : ℂ) := by
      change angularDiagonalArgument η 0 (diagonalResolvent x j E η) =
        (η : ℂ) * (-Complex.I * diagonalResolvent x j E η)
      unfold angularDiagonalArgument
      push_cast
      ring
    have hSub : angularDiagonalCoefficient E η hη 0 le_rfl j x =
        ⟨(η : ℂ) * (U j : ℂ), by rw [Complex.re_ofReal_mul]; exact mul_nonneg hη.le (U j).property⟩ :=
      Subtype.ext hEq
    rw [hSub]
    exact angularWeightedProfilePair_scale hp hp₁ _ _ hη (U j)
  unfold angularDiagonalAverage unscaledAngularDiagonalAverage angularWeightedAverage
  simp only [one_smul]
  change (n : ℂ)⁻¹ • (∑ j, P (angularDiagonalCoefficient E η hη 0 le_rfl j x)) =
    ((η ^ p : ℝ) : ℂ) • ((n : ℂ)⁻¹ • (∑ j, P (U j)))
  simp_rw [hScale, ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

theorem norm_centeredAngularDiagonalAverage_eq_scale {n : ℕ} {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η)
    (μ : Measure (UpperEntries n)) (x : UpperEntries n) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
    let U := unscaledAngularDiagonalAverage (n := n) hp hp₁ hs E η hη
    ‖A x - ∫ y, A y ∂μ‖ = η ^ p * ‖U x - ∫ y, U y ∂μ‖ := by
  dsimp only
  simp_rw [angularDiagonalAverage_eq_scale_unscaled]
  let U := unscaledAngularDiagonalAverage (n := n) hp hp₁ hs E η hη
  let c : ℂ := (η ^ p : ℝ)
  change ‖c • U x - ∫ y, c • U y ∂μ‖ = η ^ p * ‖U x - ∫ y, U y ∂μ‖
  rw [integral_smul (μ := μ) c U, ← smul_sub c (U x) (∫ y, U y ∂μ), norm_smul]
  rw [show ‖c‖ = η ^ p from Complex.norm_of_nonneg (Real.rpow_nonneg hη.le _)]

/-- The unscaled angular diagonal estimate has the exact `η^p t` threshold. -/
theorem exists_unscaledAngularDiagonalConcentration {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ μ : Measure (UpperEntries n), [IsProbabilityMeasure μ] →
      ∀ E η : ℝ, ∀ hη : 0 < η, AngularDiagonalScalarTail μ E η → ∀ {t : ℝ}, 0 < t →
      let U := unscaledAngularDiagonalAverage (n := n) hp hp₁ hs E η hη
      μ.real {x | t ≤ ‖U x - ∫ y, U y ∂μ‖} ≤
        C * (η ^ p * t) ^ (-1 / s) * Real.exp (-(n : ℝ) * (η ^ p * t) ^ (2 / s) / C) := by
  obtain ⟨C, hC, h⟩ := exists_angularDiagonalConcentration hp hp₁ hs hsP
  refine ⟨C, hC, ?_⟩
  intro n hn μ _ E η hη hTail t ht
  dsimp only
  have hpη : 0 < η ^ p := Real.rpow_pos_of_pos hη _
  have h' := h hn μ E η hη hTail (mul_pos hpη ht)
  dsimp only at h'
  simp_rw [norm_centeredAngularDiagonalAverage_eq_scale, mul_le_mul_iff_right₀ hpη] at h'
  exact h'

end LevyProbe
