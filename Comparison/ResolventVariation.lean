module

public import Reduction.Ensembles
public import Reduction.Eigenvectors
import Comparison.ResolventHeight

/-!
# Entrywise perturbation bounds for resolvents

The resolvent identity and the reciprocal-height entry bound give polynomial
Lipschitz estimates on both the matrix data and the spectral parameters.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The spectral resolvent written as a matrix. -/
def spectralResolvent {n : ℕ} (x : UpperEntries n) (E η : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => resolventEntry x i j E η)

/-- `gijeta`: the two-resolvent identity, with simultaneous perturbations of the
matrix and of the spectral parameter. -/
theorem spectralResolvent_sub {n : ℕ} (x y : UpperEntries n) (E E' : ℝ) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') :
    spectralResolvent x E η - spectralResolvent y E' η' =
      spectralResolvent x E η * (shiftedMatrix y E' η' - shiftedMatrix x E η) * spectralResolvent y E' η' := by
  let A := shiftedMatrix x E η
  let B := shiftedMatrix y E' η'
  let R := spectralResolvent x E η
  let S := spectralResolvent y E' η'
  have hR : R * A = 1 := mul_eq_one_comm.2 (shiftedMatrix_mul_resolvent x E η hη.ne')
  have hS : B * S = 1 := shiftedMatrix_mul_resolvent y E' η' hη'.ne'
  change R - S = R * (B-A) * S
  rw [mul_sub, sub_mul, mul_assoc R B S, hR, hS, mul_one, one_mul]

private theorem norm_resolventEntry_sub_le_of_shifted_bound {n : ℕ} (x y : UpperEntries n)
    (i j : Fin n) (E E' : ℝ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k l, ‖(shiftedMatrix y E' η' - shiftedMatrix x E η) k l‖ ≤ B) :
    ‖resolventEntry x i j E η - resolventEntry y i j E' η'‖ ≤ (n : ℝ)^2 * η⁻¹ * (η')⁻¹ * B := by
  let R := spectralResolvent x E η
  let S := spectralResolvent y E' η'
  let T := shiftedMatrix y E' η' - shiftedMatrix x E η
  have hR : ∀ k l, ‖R k l‖ ≤ η⁻¹ := fun k l => norm_resolventEntry_le_inv_height x k l E hη
  have hS : ∀ k l, ‖S k l‖ ≤ (η')⁻¹ := fun k l => norm_resolventEntry_le_inv_height y k l E' hη'
  have hT : ∀ k l, ‖T k l‖ ≤ B := h
  have hRT (l : Fin n) : ‖(R * T) i l‖ ≤ (n : ℝ) * (η⁻¹ * B) := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, ‖R i k * T k l‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, η⁻¹ * B := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hR i k) (hT k l) (norm_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  have hdiff : resolventEntry x i j E η - resolventEntry y i j E' η' = (R * T * S) i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (spectralResolvent_sub x y E E' hη hη')
  rw [hdiff, Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖(R * T) i k * S k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ((n : ℝ) * (η⁻¹ * B)) * (η')⁻¹ := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hRT k) (hS k j) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- At fixed spectral parameter, a shifted-matrix increment is exactly the
entrywise complexification of the original increment. -/
theorem shiftedMatrix_sub_apply_same_parameter {n : ℕ} (x y : UpperEntries n)
    (k l : Fin n) (E η : ℝ) :
    (shiftedMatrix y E η - shiftedMatrix x E η) k l =
      (((symmetricFill y) k l - (symmetricFill x) k l : ℝ) : ℂ) := by
  simp only [shiftedMatrix, Matrix.sub_apply, RingHom.mapMatrix_apply, sub_sub_sub_cancel_right,
    Complex.ofReal_sub] <;> rfl

/-- `resolvent-scale-comparison`: changing the matrix entries at one positive height. -/
theorem norm_resolventEntry_sub_matrix_le {n : ℕ} (x y : UpperEntries n) (i j : Fin n) (E : ℝ)
    {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (h : ∀ k, |y k - x k| ≤ B) :
    ‖resolventEntry x i j E η - resolventEntry y i j E η‖ ≤ (n : ℝ)^2 * η⁻¹ * η⁻¹ * B := by
  refine norm_resolventEntry_sub_le_of_shifted_bound x y i j E E hη hη hB fun k l => ?_
  rw [shiftedMatrix_sub_apply_same_parameter, Complex.norm_real, Real.norm_eq_abs]
  exact h _

/-- `bddeltaprobabilityestimate2`: perturbing the spectral parameter at fixed
matrix data. A polynomial dimension factor is sufficient for the spectral net. -/
theorem norm_resolventEntry_sub_spectral_le {n : ℕ} (x : UpperEntries n) (i j : Fin n) (E E' : ℝ)
    {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ‖resolventEntry x i j E η - resolventEntry x i j E' η'‖ ≤
      (n : ℝ)^2 * η⁻¹ * (η')⁻¹ * (|E - E'| + |η - η'|) := by
  refine norm_resolventEntry_sub_le_of_shifted_bound x x i j E E' hη hη' (by positivity) fun k l => ?_
  by_cases hkl : k = l
  · subst l
    have hnorm : ‖((E - E' : ℝ) : ℂ) + ((η - η' : ℝ) : ℂ) * Complex.I‖ ≤ |E - E'| + |η - η'| := by
      simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le (((E - E' : ℝ) : ℂ)) (((η - η' : ℝ) : ℂ) * Complex.I)
    convert hnorm using 2
    simp only [shiftedMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sub]
    ring
  · simp [shiftedMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hkl]
    positivity

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a-b| := by
  have hordered (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
      Real.sqrt u - Real.sqrt v ≤ Real.sqrt (u-v) := by
    have hu := hv.trans hvu
    have hmono := Real.sqrt_le_sqrt hvu
    have hprod : v ≤ Real.sqrt u * Real.sqrt v := by
      calc
        v = Real.sqrt v * Real.sqrt v := by rw [← pow_two, Real.sq_sqrt hv]
        _ ≤ _ := mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ (sub_nonneg.mpr hmono) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (sub_nonneg.mpr hvu)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hordered b a ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hordered a b hb hba

private theorem interpolate_noise_difference_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |Real.sqrt (1 - s^2) - Real.sqrt (1 - t^2)| ≤ 2 * Real.sqrt |s-t| := by
  have hs' : 0 ≤ 1 - s^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hs.1 hs.2 2)
  have ht' : 0 ≤ 1 - t^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht.1 ht.2 2)
  have habs : |(1 - s^2) - (1 - t^2)| ≤ 2 * |s-t| := by
    rw [show (1 - s^2) - (1 - t^2) = -(s-t)*(s+t) by ring, abs_mul, abs_neg,
      abs_of_nonneg (add_nonneg hs.1 ht.1)]
    exact (mul_le_mul_of_nonneg_left (show s+t ≤ 2 by linarith [hs.2, ht.2]) (abs_nonneg _)).trans_eq
      (mul_comm _ _)
  refine (abs_sqrt_sub_sqrt_le hs' ht').trans ((Real.sqrt_le_sqrt habs).trans ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private theorem le_sqrt_of_nonneg_of_le_one {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) : u ≤ Real.sqrt u := by
  have h := Real.sqrt_le_sqrt hu₁
  rw [Real.sqrt_one] at h
  calc
    u = Real.sqrt u * Real.sqrt u := by rw [← pow_two, Real.sq_sqrt hu]
    _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = Real.sqrt u := mul_one _

/-- `pdeltaetaincrease`: the interpolation is uniformly Hölder continuous in
its parameter on samples with a bound on the GOE entries. -/
theorem abs_interpolate_sub_le {α : ℝ} {n : ℕ} (hn : 0 < n) (p : Cutoffs α) (law : EntryLaw α)
    (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) {s t B : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (htime : gaussianTime p law n ≤ 1)
    (hW : |xw.2 k| ≤ B) :
    |interpolate p law s xw k - interpolate p law t xw k| ≤ (1 + 2 * B) * Real.sqrt |s-t| := by
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hν : 0 < p.ν := p.ρ_pos.trans p.ρ_lt_ν
  have hcutoff : Real.rpow n (-p.ν) ≤ 1 := by
    change (n : ℝ) ^ (-p.ν) ≤ 1
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hν.le))
  let a := xw.1 k - removed p xw.1 k
  have ha : |a| ≤ 1 := by
    dsimp only [a, removed]
    split <;> rename_i hx
    · simp
    · rw [sub_zero]
      exact (lt_of_not_ge hx).le.trans hcutoff
  have hparam : |s-t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hsqrt := le_sqrt_of_nonneg_of_le_one (abs_nonneg (s-t)) hparam
  have htime' : Real.sqrt (gaussianTime p law n) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt htime
  let d := Real.sqrt (1 - s^2) - Real.sqrt (1 - t^2)
  have hd : |d| ≤ 2 * Real.sqrt |s-t| := interpolate_noise_difference_le hs ht
  have heq : interpolate p law s xw k - interpolate p law t xw k =
      (s-t)*a + d * Real.sqrt (gaussianTime p law n) * xw.2 k := by
    unfold interpolate a d
    ring
  rw [heq]
  calc
    _ ≤ |(s-t)*a| + |d * Real.sqrt (gaussianTime p law n) * xw.2 k| := abs_add_le _ _
    _ = |s-t| * |a| + |d| * Real.sqrt (gaussianTime p law n) * |xw.2 k| := by
      simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (gaussianTime p law n))]
    _ ≤ Real.sqrt |s-t| * 1 + (2 * Real.sqrt |s-t|) * 1 * B := by
      refine add_le_add (mul_le_mul hsqrt ha (abs_nonneg _) (Real.sqrt_nonneg _)) ?_
      exact mul_le_mul (mul_le_mul hd htime' (Real.sqrt_nonneg _) (by positivity)) hW
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- `pdeltaetaincrease`: Hölder control of the resolvent as the interpolation
parameter moves, with a deterministic polynomial factor at low heights. -/
theorem norm_resolventEntry_interpolate_sub_le {α : ℝ} {n : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (xw : UpperEntries n × UpperEntries n)
    (i j : Fin n) (E : ℝ) {η s t B : ℝ} (hη : 0 < η)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (htime : gaussianTime p law n ≤ 1) (hB : 0 ≤ B) (hW : ∀ k, |xw.2 k| ≤ B) :
    ‖resolventEntry (interpolate p law s xw) i j E η - resolventEntry (interpolate p law t xw) i j E η‖ ≤
      (n : ℝ)^2 * η⁻¹ * η⁻¹ * ((1 + 2 * B) * Real.sqrt |s-t|) := by
  refine norm_resolventEntry_sub_matrix_le _ _ i j E hη (by positivity) fun k => ?_
  simpa only [abs_sub_comm] using abs_interpolate_sub_le hn p law xw k hs ht htime (hW k)

end LevyProbe
