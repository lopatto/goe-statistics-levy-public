module

public import Gaussian.DysonPaddedJoinedWindow
public import Gaussian.ScalarEquation

/-! The exact local empirical trace after adding distant ghost ranks. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators

namespace LevyProbe

/-- The distant ghost contribution in the normalized enlarged trace. -/
def dysonPaddedGhostTrace {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) : ℂ :=
  (((2*n+1:ℕ):ℂ))⁻¹ *
    ∑ i : Fin n, ((y (dysonPaddedGhostRank center i):ℂ)-z)⁻¹

/-- The physical local density uses the original weight per native rank.
When normalized as an enlarged probability measure, its exact native
contribution has mass ((n+1)/(2n+1)). -/
theorem stieltjesVector_dysonPadded_eq {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) :
    stieltjesVector y z =
      (((n+1:ℕ):ℂ)/((2*n+1:ℕ):ℂ))*(stieltjesVector (y ∘ dysonPaddedRank center) z)+
        dysonPaddedGhostTrace center y z := by
  let f (i : Fin (2*n+1)) := ((y i:ℂ)-z)⁻¹
  have hPart : ∑ i, f i = (∑ i : Fin (n+1), f (dysonPaddedRank center i))+
      ∑ j : Fin n, f (dysonPaddedGhostRank center j) := by
    rw [← (dysonPaddedRankEquiv center).sum_comp f,Fintype.sum_sum_type]
    simp only [dysonPaddedRankEquiv_native,dysonPaddedRankEquiv_ghost]
  have hN : (((n+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hM : (((2*n+1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2*n))
  unfold stieltjesVector dysonPaddedGhostTrace
  simp only [Fintype.card_fin,Function.comp_apply]
  change (((2*n+1:ℕ):ℂ))⁻¹ * (∑ i, f i) = _
  rw [hPart]
  dsimp only [f]
  field_simp

private theorem norm_paddedPole_ge_of_real_gap (a δ : ℝ) (z : ℂ) (h : δ ≤ |a-z.re|) :
    δ ≤ ‖(a:ℂ)-z‖ := by
  exact h.trans (by simpa only [Complex.sub_re,Complex.ofReal_re] using
    Complex.abs_re_le_norm ((a:ℂ)-z))

/-- The distant atoms contribute at most their mass times the inverse
distance to the local spectral window. -/
theorem norm_dysonPaddedGhostTrace_le {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ i : Fin n, δ ≤ |y (dysonPaddedGhostRank center i)-z.re|) :
    ‖dysonPaddedGhostTrace center y z‖ ≤ ((n:ℝ)/((2*n+1:ℕ):ℝ))*δ⁻¹ := by
  unfold dysonPaddedGhostTrace
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hSum : ‖∑ i : Fin n, ((y (dysonPaddedGhostRank center i):ℂ)-z)⁻¹‖ ≤ (n:ℝ)*δ⁻¹ := by
    calc
      _ ≤ ∑ i : Fin n, ‖((y (dysonPaddedGhostRank center i):ℂ)-z)⁻¹‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, δ⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [norm_inv]
        exact inv_anti₀ hδ (norm_paddedPole_ge_of_real_gap _ _ z (hGap i))
      _ = _ := by simp [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- The imaginary part of the distant contribution is smaller by a
further inverse distance and vanishes on the real axis. -/
theorem im_dysonPaddedGhostTrace_bounds {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) (hz : 0 ≤ z.im) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ i : Fin n, δ ≤ |y (dysonPaddedGhostRank center i)-z.re|) :
    0 ≤ (dysonPaddedGhostTrace center y z).im ∧
      (dysonPaddedGhostTrace center y z).im ≤ ((n:ℝ)/((2*n+1:ℕ):ℝ))*(z.im/δ^2) := by
  let w (i : Fin n) := (y (dysonPaddedGhostRank center i):ℂ)-z
  have hPart (i : Fin n) : ((w i)⁻¹).im = z.im/Complex.normSq (w i) := by
    rw [Complex.inv_im]
    congr 1
    dsimp [w]
    rw [zero_sub,neg_neg]
  have hDen (i : Fin n) : δ^2 ≤ Complex.normSq (w i) := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ hδ.le
      (norm_paddedPole_ge_of_real_gap _ _ z (hGap i)) _
  unfold dysonPaddedGhostTrace
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.im_ofReal_mul,Complex.im_sum]
  change let k := (((2*n+1:ℕ):ℝ))⁻¹
    ; 0 ≤ k*(∑ i : Fin n, ((w i)⁻¹).im) ∧
      k*(∑ i : Fin n, ((w i)⁻¹).im) ≤ _
  dsimp only
  simp_rw [hPart]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      div_nonneg hz (Complex.normSq_nonneg _))
  · have hSum : ∑ i : Fin n, z.im/Complex.normSq (w i) ≤ (n:ℝ)*(z.im/δ^2) := calc
      _ ≤ ∑ _i : Fin n, z.im/δ^2 := Finset.sum_le_sum fun i _ => by
        exact div_le_div_of_nonneg_left hz (by positivity) (hDen i)
      _ = _ := by simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by rw [div_eq_mul_inv (n:ℝ)]; ring)

/-- The original lower and upper local Poisson bounds transfer to the
enlarged system with the exact native mass factor and a controlled tail. -/
theorem im_stieltjesVector_dysonPadded_bounds {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) (hz : 0 ≤ z.im) {δ lower upper : ℝ}
    (hδ : 0 < δ) (hGap : ∀ i : Fin n, δ ≤ |y (dysonPaddedGhostRank center i)-z.re|)
    (hLower : lower ≤ (stieltjesVector (y ∘ dysonPaddedRank center) z).im)
    (hUpper : (stieltjesVector (y ∘ dysonPaddedRank center) z).im ≤ upper) :
    let κ := ((n+1:ℕ):ℝ)/((2*n+1:ℕ):ℝ)
    κ*lower ≤ (stieltjesVector y z).im ∧
      (stieltjesVector y z).im ≤ κ*upper + ((n:ℝ)/((2*n+1:ℕ):ℝ))*(z.im/δ^2) := by
  intro κ
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  rw [stieltjesVector_dysonPadded_eq center,Complex.add_im,← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.im_ofReal_mul]
  have hGhost := im_dysonPaddedGhostTrace_bounds center y z hz hδ hGap
  exact ⟨(mul_le_mul_of_nonneg_left hLower hκ).trans (le_add_of_nonneg_right hGhost.1),
    add_le_add (mul_le_mul_of_nonneg_left hUpper hκ) hGhost.2⟩

end LevyProbe
