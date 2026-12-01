module

public import Limiting.AngularProfileRegularity
public import Limiting.AngularWeightedAverage
public import Local.Resolvent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The normalized angular profiles of the finite resolvent diagonal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace LevyProbe

/-- Rotate, scale by the height, and add the real smoothing parameter. -/
def angularDiagonalArgument (η ε : ℝ) (w : ℂ) : ℂ :=
  (-Complex.I * (η : ℂ)) * w + (ε : ℂ)

@[simp] theorem angularDiagonalArgument_re (η ε : ℝ) (w : ℂ) :
    (angularDiagonalArgument η ε w).re = η * w.im + ε := by
  simp [angularDiagonalArgument, Complex.mul_re, Complex.mul_im]

theorem norm_angularDiagonalArgument_le {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) {w : ℂ}
    (hw : ‖w‖ ≤ η⁻¹) : ‖angularDiagonalArgument η ε w‖ ≤ 1 + ε := by
  unfold angularDiagonalArgument
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hη.le,
    Complex.norm_of_nonneg hε]
  have h := mul_le_mul_of_nonneg_left hw hη.le
  rw [mul_inv_cancel₀ hη.ne'] at h
  exact add_le_add_left h _

theorem norm_angularDiagonalArgument_sub {η ε : ℝ} (hη : 0 ≤ η) (w v : ℂ) :
    ‖angularDiagonalArgument η ε w - angularDiagonalArgument η ε v‖ = η * ‖w - v‖ := by
  have h : angularDiagonalArgument η ε w - angularDiagonalArgument η ε v =
      (-Complex.I * (η : ℂ)) * (w - v) := by unfold angularDiagonalArgument; ring
  rw [h, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hη]

/-- A genuine diagonal coefficient belongs to the closed right half-plane. -/
def angularDiagonalCoefficient {n : ℕ} (E η : ℝ) (hη : 0 < η)
    (ε : ℝ) (hε : 0 ≤ ε) (j : Fin n) (x : UpperEntries n) : AngularHalfPlane :=
  ⟨angularDiagonalArgument η ε (diagonalResolvent x j E η), by
    rw [angularDiagonalArgument_re]
    exact add_nonneg (mul_nonneg hη.le (diagonalResolvent_im_pos x j E η hη).le) hε⟩

theorem continuous_angularDiagonalCoefficient {n : ℕ} (E η : ℝ) (hη : 0 < η)
    (ε : ℝ) (hε : 0 ≤ ε) (j : Fin n) :
    Continuous (angularDiagonalCoefficient E η hη ε hε j) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.mul (continuous_resolventEntry j j E η hη.ne')).add continuous_const

theorem norm_angularDiagonalCoefficient_le {n : ℕ} (E η : ℝ) (hη : 0 < η)
    (ε : ℝ) (hε : 0 ≤ ε) (j : Fin n) (x : UpperEntries n) :
    ‖(angularDiagonalCoefficient E η hη ε hε j x : ℂ)‖ ≤ 1 + ε :=
  norm_angularDiagonalArgument_le hη hε (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j E η hη)

/-- The normalized angular diagonal sum at a prescribed smoothing parameter. -/
def angularDiagonalAverage {n : ℕ} {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s)
    (E η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) (x : UpperEntries n) : AngularProfilePair :=
  angularWeightedAverage n (fun j => angularWeightedProfilePair (r := 1 - p + s) hp hp₁
    (by linarith) (by linarith) (angularDiagonalCoefficient E η hη ε hε j x)) (fun _ : Fin n => 1)

theorem norm_angularDiagonalAverage_le {n : ℕ} (hn : 0 < n) {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (E η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 ≤ ε) (x : UpperEntries n) :
    ‖angularDiagonalAverage hp hp₁ hs E η hη ε hε x‖ ≤ 2 * (1 + ε) ^ p := by
  let U (j : Fin n) := angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
    (angularDiagonalCoefficient E η hη ε hε j x)
  have hU (j : Fin n) : ‖U j‖ ≤ 2 * (1 + ε) ^ p := by
    have h := norm_angularWeightedProfilePair_le (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
      (angularDiagonalCoefficient E η hη ε hε j x)
    exact h.trans (mul_le_mul (max_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow (norm_nonneg _) (norm_angularDiagonalCoefficient_le E η hη ε hε j x) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num))
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change ‖(n : ℂ)⁻¹ • ∑ j, (1 : ℂ) • U j‖ ≤ _
  simp only [one_smul, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * (∑ j, ‖U j‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (n : ℝ)⁻¹ * (∑ _j : Fin n, 2 * (1 + ε) ^ p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hU j)) (inv_nonneg.mpr hN.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN.ne', one_mul]

theorem integrable_angularDiagonalAverage {n : ℕ} (hn : 0 < n) {p s : ℝ} (hp : 0 < p)
    (hp₁ : p < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ] :
    Integrable (angularDiagonalAverage hp hp₁ hs E η hη ε hε) μ := by
  have hTerm (j : Fin n) :
      Continuous (fun x : UpperEntries n => angularWeightedProfilePair (r := 1 - p + s)
        hp hp₁ (by linarith) (by linarith) (angularDiagonalCoefficient E η hη ε hε j x)) :=
    (continuous_angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)).comp
      (continuous_angularDiagonalCoefficient E η hη ε hε j)
  have hC : Continuous (angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε) := by
    unfold angularDiagonalAverage angularWeightedAverage
    simp only [one_smul]
    have hc : Continuous (fun _ : UpperEntries n => (n : ℂ)⁻¹) := continuous_const
    exact hc.smul (continuous_finsetSum Finset.univ (fun j _ => hTerm j))
  exact (integrable_const (2 * (1 + ε) ^ p)).mono' hC.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun x => norm_angularDiagonalAverage_le hn hp hp₁ hs E η hη hε x)

/-- The cost of smoothing the uncentered angular average is uniform at every matrix. -/
theorem norm_angularDiagonalAverage_sub_smoothing_le {n : ℕ} (hn : 0 < n)
    {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    (E η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (x : UpperEntries n) :
    ‖angularDiagonalAverage hp hp₁ hs E η hη 0 le_rfl x -
      angularDiagonalAverage hp hp₁ hs E η hη ε hε x‖ ≤ 20 * ε ^ s := by
  let P := angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
  let X (j : Fin n) := angularDiagonalCoefficient E η hη 0 le_rfl j x
  let Y (j : Fin n) := angularDiagonalCoefficient E η hη ε hε j x
  have hPoint (j : Fin n) : ‖P (X j) - P (Y j)‖ ≤ 20 * ε ^ s := by
    have h := norm_angularWeightedProfilePair_sub_le hp hp₁ hs hsP (X j) (Y j)
    have hEq : ‖(X j : ℂ) - (Y j : ℂ)‖ = ε := by
      change ‖angularDiagonalArgument η 0 (diagonalResolvent x j E η) -
        angularDiagonalArgument η ε (diagonalResolvent x j E η)‖ = ε
      have hEq' (w : ℂ) : angularDiagonalArgument η 0 w - angularDiagonalArgument η ε w = -(ε : ℂ) := by
        unfold angularDiagonalArgument
        push_cast
        ring
      rw [hEq', norm_neg, Complex.norm_of_nonneg hε]
    rw [hEq] at h
    have hMax : max ‖(X j : ℂ)‖ ‖(Y j : ℂ)‖ ≤ 2 := by
      have hX := norm_angularDiagonalCoefficient_le E η hη 0 le_rfl j x
      have hY := norm_angularDiagonalCoefficient_le E η hη ε hε j x
      exact max_le (hX.trans (by norm_num)) (hY.trans (by linarith))
    have hMaxP := (Real.rpow_le_rpow (show 0 ≤ max ‖(X j : ℂ)‖ ‖(Y j : ℂ)‖ from
      (norm_nonneg _).trans (le_max_left _ _)) hMax (sub_nonneg.mpr hsP.le)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (by linarith : p - s ≤ 1)).trans_eq
        (Real.rpow_one _))
    have hPow := Real.rpow_le_rpow_of_exponent_ge' hε hε₁ hs.le hsP.le
    refine h.trans ?_
    calc
      _ ≤ 4 * ε ^ s + 8 * (2 : ℝ) * ε ^ s := by
        apply add_le_add (mul_le_mul_of_nonneg_left hPow (by norm_num))
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε _)
        exact mul_le_mul (show 8 * p ≤ 8 by linarith) hMaxP
          (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_left _ _)) _) (by norm_num)
      _ = _ := by ring
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change ‖(n : ℂ)⁻¹ • ∑ j, (1 : ℂ) • P (X j) -
    (n : ℂ)⁻¹ • ∑ j, (1 : ℂ) • P (Y j)‖ ≤ _
  simp only [one_smul]
  have hEq : (n : ℂ)⁻¹ • (∑ j : Fin n, (P (X j) - P (Y j))) =
      (n : ℂ)⁻¹ • (∑ j : Fin n, P (X j)) - (n : ℂ)⁻¹ • (∑ j : Fin n, P (Y j)) := by
    rw [Finset.sum_sub_distrib]
    exact smul_sub _ _ _
  rw [← hEq, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j, ‖P (X j) - P (Y j)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, 20 * ε ^ s :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hPoint j)) (inv_nonneg.mpr hN.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN.ne', one_mul]

/-- The Jensen bound doubles the deterministic smoothing error after centering. -/
theorem norm_centeredAngularDiagonalAverage_sub_smoothing_le {n : ℕ} (hn : 0 < n)
    {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    (E η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ] (x : UpperEntries n) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
    let S := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε
    ‖(A x - ∫ y, A y ∂μ) - (S x - ∫ y, S y ∂μ)‖ ≤ 40 * ε ^ s := by
  dsimp only
  let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
  let S := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε
  have hI₁ : Integrable A μ := integrable_angularDiagonalAverage hn hp hp₁ hs E η hη le_rfl μ
  have hI₂ : Integrable S μ := integrable_angularDiagonalAverage hn hp hp₁ hs E η hη hε μ
  have hPoint (x : UpperEntries n) : ‖A x - S x‖ ≤ 20 * ε ^ s :=
    norm_angularDiagonalAverage_sub_smoothing_le hn hp hp₁ hs hsP E η hη hε hε₁ x
  have hMean : ‖(∫ y, A y ∂μ) - ∫ y, S y ∂μ‖ ≤ 20 * ε ^ s := by
    rw [← integral_sub hI₁ hI₂]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hPoint)
  change ‖(A x - ∫ y, A y ∂μ) - (S x - ∫ y, S y ∂μ)‖ ≤ _
  rw [show (A x - ∫ y, A y ∂μ) - (S x - ∫ y, S y ∂μ) =
    (A x - S x) - ((∫ y, A y ∂μ) - ∫ y, S y ∂μ) by abel]
  exact ((norm_sub_le _ _).trans (add_le_add (hPoint x) hMean)).trans_eq (by ring)

end LevyProbe
