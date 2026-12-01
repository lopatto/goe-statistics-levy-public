module

public import Gaussian.GOEHermiteProjectionCD
public import Gaussian.GOEHermiteKernel
import Gaussian.GOEGUECountVariance
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! Pointwise central and far estimates for the Hermite projection
across a half-line boundary. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

/-- Projection kernel of the first `n` Hermite modes. -/
def hermiteProjectionKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, hermiteFunction i x * hermiteFunction i y

private theorem hermiteProjectionKernel_sq_eq_sum (n : ℕ) (x y : ℝ) :
    hermiteProjectionKernel n x y ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (hermiteFunction i x * hermiteFunction j x) * (hermiteFunction i y * hermiteFunction j y) := by
  unfold hermiteProjectionKernel
  rw [← Fin.sum_univ_eq_sum_range (fun i => hermiteFunction i x * hermiteFunction i y),
    pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The square of the finite projection kernel is integrable on the full plane. -/
theorem integrable_hermiteProjectionKernel_sq (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => hermiteProjectionKernel n z.1 z.2 ^ 2)
      ((volume : Measure ℝ).prod volume) := by
  simp_rw [hermiteProjectionKernel_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (integrable_hermiteFunction_mul i j).mul_prod (integrable_hermiteFunction_mul i j)

private theorem abs_scaled_hermiteProduct_le_of_sq_le {n j k : ℕ} (hn : 0 < n)
    (hj : n ≤ j + 1) (hk : n ≤ k + 1) {x y : ℝ}
    (hx : x ^ 2 ≤ ((j : ℝ) + 1) / 2) (hy : y ^ 2 ≤ ((k : ℝ) + 1) / 2) :
    |Real.sqrt ((n : ℝ) / 2) * (hermiteFunction j x * hermiteFunction k y)| ≤
      8 * hermiteFunction 0 0 ^ 2 := by
  let R := Real.sqrt (n : ℝ)
  let C := hermiteFunction 0 0 ^ 2
  have hR : 0 < R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsize (l : ℕ) (hl : n ≤ l + 1) {z : ℝ} (hz : z ^ 2 ≤ ((l : ℝ) + 1) / 2) :
      hermiteFunction l z ^ 2 ≤ 8 * C / R := by
    refine (hermiteFunction_sq_bounds_of_sq_le l hz).1.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) hR (Real.sqrt_le_sqrt ?_)
    exact_mod_cast hl
  have hprod : |hermiteFunction j x * hermiteFunction k y| ≤ 8 * C / R := by
    rw [abs_mul]
    nlinarith only [hsize j hj hx, hsize k hk hy, sq_abs (hermiteFunction j x),
      sq_abs (hermiteFunction k y), sq_nonneg (|hermiteFunction j x| - |hermiteFunction k y|)]
  have hroot : Real.sqrt ((n : ℝ) / 2) ≤ R :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ R * (8 * C / R) := mul_le_mul hroot hprod (abs_nonneg _) hR.le
    _ = _ := by
      field_simp [hR.ne']
      rfl

/-- Below the turning point, the Christoffel–Darboux numerator is uniformly bounded. -/
theorem abs_sub_mul_hermiteProjectionKernel_le {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ^ 2 ≤ (n : ℝ) / 2) (hy : y ^ 2 ≤ (n : ℝ) / 2) :
    |(x - y) * hermiteProjectionKernel n x y| ≤ 16 * hermiteFunction 0 0 ^ 2 := by
  have hPrev : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)
  have hx' : x ^ 2 ≤ (((n - 1 : ℕ) : ℝ) + 1) / 2 := by rwa [hPrev]
  have hy' : y ^ 2 ≤ (((n - 1 : ℕ) : ℝ) + 1) / 2 := by rwa [hPrev]
  have hx₀ : x ^ 2 ≤ ((n : ℝ) + 1) / 2 := by linarith
  have hy₀ : y ^ 2 ≤ ((n : ℝ) + 1) / 2 := by linarith
  unfold hermiteProjectionKernel
  rw [sub_mul_hermiteProjection_eq_boundary, mul_sub]
  exact (abs_sub _ _).trans ((add_le_add
    (abs_scaled_hermiteProduct_le_of_sq_le hn (by omega) (by omega) hx₀ hy')
    (abs_scaled_hermiteProduct_le_of_sq_le hn (by omega) (by omega) hx' hy₀)).trans_eq (by ring))

/-- A separation of half the classical oscillator radius cancels the
size factor in the Christoffel–Darboux square. -/
theorem hermiteProjectionKernel_sq_le_far {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hxy : Real.sqrt (n : ℝ) / 2 ≤ |x - y|) :
    hermiteProjectionKernel n x y ^ 2 ≤
      4 * (hermiteFunction n x ^ 2 * hermiteFunction (n - 1) y ^ 2 +
        hermiteFunction (n - 1) x ^ 2 * hermiteFunction n y ^ 2) := by
  let U := hermiteFunction n x * hermiteFunction (n - 1) y
  let V := hermiteFunction (n - 1) x * hermiteFunction n y
  let K := hermiteProjectionKernel n x y
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDist : (n : ℝ) / 4 ≤ (x - y) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (n : ℝ) / 2 by positivity) hxy 2
    rwa [div_pow, Real.sq_sqrt hn₀.le, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hCD : (x - y) ^ 2 * K ^ 2 = ((n : ℝ) / 2) * (U - V) ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) (sub_mul_hermiteProjection_eq_boundary n x y)
    simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ (n : ℝ) / 2 by positivity), U, V, K,
      hermiteProjectionKernel] using h
  have hSquare : (U - V) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by nlinarith only [sq_nonneg (U + V)]
  change K ^ 2 ≤ 4 * (hermiteFunction n x ^ 2 * hermiteFunction (n - 1) y ^ 2 +
    hermiteFunction (n - 1) x ^ 2 * hermiteFunction n y ^ 2)
  rw [← mul_pow, ← mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) / 4 by positivity)
  calc
    _ ≤ (x - y) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hDist (sq_nonneg K)
    _ = ((n : ℝ) / 2) * (U - V) ^ 2 := hCD
    _ ≤ ((n : ℝ) / 2) * (2 * (U ^ 2 + V ^ 2)) := mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ = _ := by unfold U V; ring

end LevyProbe
