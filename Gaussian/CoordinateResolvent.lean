module

public import Gaussian.NativeRegularity

/-! The coordinate and pairwise test directions used in Appendix A. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- `mestimategijestimate`: the coordinate direction for a diagonal entry and
the normalized coordinate sum for an off-diagonal entry. -/
def coordinateDirection {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  if i = j then Pi.single (M := fun _ : Fin n => ℝ) i 1
  else fun l => (Pi.single (M := fun _ : Fin n => ℝ) i 1 l + Pi.single (M := fun _ : Fin n => ℝ) j 1 l) / Real.sqrt 2

private theorem sum_coordinateDirection_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i j : Fin n) (f : Fin n → 𝕜) :
    (∑ l, (RCLike.ofReal (coordinateDirection i j l) : 𝕜) * f l) =
      if i = j then f i else (f i + f j) / RCLike.ofReal (Real.sqrt 2) := by
  classical
  by_cases hij : i = j
  · simp [coordinateDirection, hij, Pi.single_apply, ite_mul]
  · simp only [coordinateDirection, hij, ite_false, RCLike.ofReal_div, RCLike.ofReal_add]
    simp_rw [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    simp [Pi.single_apply, apply_ite, ite_mul]

private theorem sum_coordinateDirection_mul_real {n : ℕ} (i j : Fin n) (f : Fin n → ℝ) :
    (∑ l, coordinateDirection i j l * f l) =
      if i = j then f i else (f i + f j) / Real.sqrt 2 := by
  simpa using (sum_coordinateDirection_mul (𝕜 := ℝ) i j f)

/-- `mestimategijestimate`: each direction in the polarization family has Euclidean mass one. -/
theorem sum_sq_coordinateDirection {n : ℕ} (i j : Fin n) :
    (∑ l, coordinateDirection i j l ^ 2) = 1 := by
  simp only [pow_two, sum_coordinateDirection_mul_real]
  by_cases hij : i = j
  · simp [coordinateDirection, hij]
  · have hc : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    simp [coordinateDirection, hij, Pi.single_apply]
    calc
      ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) / Real.sqrt 2 = 2 / (Real.sqrt 2)^2 := by
        field_simp
        norm_num
      _ = 1 := by norm_num

/-- `mestimategijestimate`: the directional resolvent quadratic form. -/
def directionalResolvent {n : ℕ} (x : UpperEntries n) (E η : ℝ) (q : Fin n → ℝ) : ℂ :=
  ∑ i, ∑ j, (q i : ℂ) * resolventEntry x i j E η * q j

private theorem resolventEntry_swap {n : ℕ} (x : UpperEntries n) (i j : Fin n) (E η : ℝ) :
    resolventEntry x i j E η = resolventEntry x j i E η := by
  unfold resolventEntry
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm ((symmetricFill_isHermitian x).eigenvectorBasis a i)]

/-- `mestimategijestimate`: the diagonal and pairwise-sum polarization identities. -/
theorem directionalResolvent_coordinateDirection {n : ℕ} (x : UpperEntries n) (E η : ℝ)
    (i j : Fin n) :
    directionalResolvent x E η (coordinateDirection i j) =
      if i = j then resolventEntry x i i E η else
        resolventEntry x i j E η + (resolventEntry x i i E η + resolventEntry x j j E η) / 2 := by
  classical
  have heval (f : Fin n → ℂ) :
      (∑ l, (coordinateDirection i j l : ℂ) * f l) =
        if i = j then f i else (f i + f j) / (Real.sqrt 2 : ℂ) :=
    sum_coordinateDirection_mul (𝕜 := ℂ) i j f
  unfold directionalResolvent
  simp_rw [mul_right_comm (_ : ℂ) (resolventEntry x _ _ E η) (_ : ℂ), mul_assoc, ← Finset.mul_sum]
  simp_rw [heval]
  by_cases hij : i = j
  · simp [hij]
  · simp only [ite_eq_right hij]
    rw [← resolventEntry_swap x i j E η]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ = (resolventEntry x i i E η + 2 * resolventEntry x i j E η +
            resolventEntry x j j E η) / (Real.sqrt 2 : ℂ)^2 := by ring
      _ = _ := by rw [hsq]; ring

private def coordinateWeight {n : ℕ} (x : UpperEntries n) (i j k : Fin n) : ℝ :=
  (∑ l, coordinateDirection i j l * (symmetricFill_isHermitian x).eigenvectorBasis k l) ^ 2

private theorem sum_coordinateWeight {n : ℕ} (x : UpperEntries n) (i j : Fin n) :
    (∑ k, coordinateWeight x i j k) = 1 := by
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (coordinateDirection i j)
  have h := b.sum_sq_inner_right q
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
  rw [EuclideanSpace.real_norm_sq_eq] at h
  exact h.trans (sum_sq_coordinateDirection i j)

private theorem coordinateWeight_le {n : ℕ} (x : UpperEntries n) (i j k : Fin n) :
    coordinateWeight x i j k ≤ (symmetricFill_isHermitian x).eigenvectorBasis k i ^ 2 +
      (symmetricFill_isHermitian x).eigenvectorBasis k j ^ 2 := by
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  change (∑ l, coordinateDirection i j l * b k l)^2 ≤ (b k i)^2 + (b k j)^2
  rw [sum_coordinateDirection_mul_real]
  by_cases hij : i = j
  · simp [hij, sq_nonneg]
  · rw [ite_eq_right hij, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (b k i - b k j)]

private theorem diagonalResolvent_im_sum_poles {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) :
    (diagonalResolvent x i E η).im = ∑ k, (symmetricFill_isHermitian x).eigenvectorBasis k i ^ 2 *
      (η / ((eigenvalue x k - E)^2 + η^2)) := by
  rw [diagonalResolvent, resolventEntry, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [div_eq_mul_inv, Complex.inv_im, Complex.sub_im,
    Complex.mul_im, Complex.sub_re, Complex.mul_re, Complex.normSq_apply, pow_two]

/-- `mestimategijestimate`: an initial diagonal bound controls every comparison
form in the finite family used for polarization. -/
theorem norm_comparisonQuadraticForm_coordinateDirection {n : ℕ} (x : UpperEntries n)
    (s E η H B : ℝ) (hv : 0 < (subordinatePoint x s E η).im)
    (hvH : (subordinatePoint x s E η).im ≤ H)
    (hreg : ∀ v ∈ Icc (subordinatePoint x s E η).im H, ∀ l,
      ‖diagonalResolvent x l (subordinatePoint x s E η).re v‖ ≤ B)
    (i j : Fin n) :
    ‖comparisonQuadraticForm x s E η (coordinateDirection i j)‖ ≤
      2 / H + 4 * B + 10 * B * Real.log (H/(subordinatePoint x s E η).im) := by
  let w := subordinatePoint x s E η
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  let β := coordinateWeight x i j
  have hregβ (v : ℝ) (hv' : v ∈ Icc w.im H) : ∑ k, β k *
      (v / ((eigenvalue x k - w.re)^2 + v^2)) ≤ 2*B := by
    have hv₀ := hv.trans_le hv'.1
    have hi := (Complex.im_le_norm _).trans (hreg v hv' i)
    have hj := (Complex.im_le_norm _).trans (hreg v hv' j)
    calc
      _ ≤ ∑ k, ((b k i)^2 + (b k j)^2) *
          (v / ((eigenvalue x k - w.re)^2 + v^2)) := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (coordinateWeight_le x i j k) (by positivity)
      _ = (diagonalResolvent x i w.re v).im + (diagonalResolvent x j w.re v).im := by
        rw [diagonalResolvent_im_sum_poles, diagonalResolvent_im_sum_poles]
        simp only [b, add_mul, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  have hb := weighted_inversePole_norm_le_of_im_le (eigenvalue x) β w.re (2*B) hv hvH
    (fun k => sq_nonneg _) (sum_coordinateWeight x i j) hregβ
  have harg : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
  rw [harg] at hb
  have hpole (k : Fin n) : comparisonDenominator x s E η k = inversePole (eigenvalue x) w k := by
    simp only [comparisonDenominator, inversePole, w, subordinatePoint, sub_add_eq_sub_sub]
    rw [mul_comm Complex.I (η : ℂ)]
  unfold comparisonQuadraticForm
  simp_rw [hpole]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ k, β k * ‖inversePole (eigenvalue x) w k‖ := by
      apply Finset.sum_congr rfl
      intro k _
      change ‖(β k : ℂ) * inversePole (eigenvalue x) w k‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ β k from sq_nonneg _)]
    _ ≤ _ := hb.trans_eq (by ring)

end LevyProbe
