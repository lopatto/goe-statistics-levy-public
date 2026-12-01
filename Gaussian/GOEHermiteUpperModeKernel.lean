module

public import Gaussian.GOEHermiteProjectionDiagonal
public import Gaussian.GOEHermiteModifiedEnergy

/-! Hermite projection kernel bounds expressed through its single upper mode. -/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped BigOperators

namespace LevyProbe

/-- The lower mode in Christoffel–Darboux can be eliminated exactly. -/
theorem sub_mul_hermiteProjectionKernel_eq_upperMode (n : ℕ) (x y : ℝ) :
    (x - y) * hermiteProjectionKernel n x y =
      (hermiteFunction n x * deriv (hermiteFunction n) y - deriv (hermiteFunction n) x * hermiteFunction n y +
        (y - x) * hermiteFunction n x * hermiteFunction n y) / 2 := by
  let a := Real.sqrt (2 * (n : ℝ))
  let f := hermiteFunction n
  let u := hermiteFunction (n - 1)
  have hScale : Real.sqrt ((n : ℝ) / 2) = a / 2 := by
    unfold a
    rw [show (n : ℝ) / 2 = (2 * (n : ℝ)) / 4 by ring, Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hLadder (z : ℝ) : z * f z + deriv f z = a * u z := mul_add_deriv_hermiteFunction n z
  change (x - y) * (∑ i ∈ Finset.range n, hermiteFunction i x * hermiteFunction i y) = _
  rw [sub_mul_hermiteProjection_eq_boundary, hScale]
  change a / 2 * (f x * u y - u x * f y) = _
  calc
    _ = (f x * (a * u y) - (a * u x) * f y) / 2 := by ring
    _ = _ := by rw [← hLadder x, ← hLadder y]; unfold f; ring

private theorem sq_sub_add_le_three_sum_squares (u v w : ℝ) :
    ((u - v + w) / 2) ^ 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
  nlinarith only [sq_nonneg (u + v), sq_nonneg (u - w), sq_nonneg (v + w),
    sq_nonneg u, sq_nonneg v, sq_nonneg w]

/-- The projection square is bounded by the two separated upper-mode terms and the square product. -/
theorem hermiteProjectionKernel_sq_le_upperMode {n : ℕ} {x y d : ℝ}
    (hd : 0 < d) (hsep : d ≤ |x - y|) :
    hermiteProjectionKernel n x y ^ 2 ≤ hermiteFunction n x ^ 2 * hermiteFunction n y ^ 2 +
      (hermiteFunction n x ^ 2 * deriv (hermiteFunction n) y ^ 2 +
        deriv (hermiteFunction n) x ^ 2 * hermiteFunction n y ^ 2) / d ^ 2 := by
  let f := hermiteFunction n
  let u := deriv f
  let D := (x - y) ^ 2
  let P := f x ^ 2 * f y ^ 2
  let T := f x ^ 2 * u y ^ 2 + u x ^ 2 * f y ^ 2
  let v := hermiteProjectionKernel n x y ^ 2
  have hD : d ^ 2 ≤ D := by
    have h := pow_le_pow_left₀ hd.le hsep 2
    rwa [sq_abs] at h
  have hD₀ : 0 < D := (pow_pos hd _).trans_le hD
  have hBound : D * v ≤ T + D * P := by
    have h := sq_sub_add_le_three_sum_squares (f x * u y) (u x * f y) ((y - x) * f x * f y)
    change ((f x * u y - u x * f y + (y - x) * f x * f y) / 2) ^ 2 ≤ _ at h
    rw [← show (x - y) * hermiteProjectionKernel n x y = _ from sub_mul_hermiteProjectionKernel_eq_upperMode n x y,
      mul_pow] at h
    exact h.trans_eq (by unfold T D P; ring)
  have hv : v ≤ P + T / D := by
    apply le_of_mul_le_mul_left _ hD₀
    refine hBound.trans_eq ?_
    field_simp [hD₀.ne']
    ring
  exact hv.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold T; positivity) (pow_pos hd _) hD))

/-- Cauchy–Schwarz bounds the projection square by the product of its diagonal values. -/
theorem hermiteProjectionKernel_sq_le_diagonal_mul (n : ℕ) (x y : ℝ) :
    hermiteProjectionKernel n x y ^ 2 ≤ hermiteProjectionDiagonal n x * hermiteProjectionDiagonal n y := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun i => hermiteFunction i x) (fun i => hermiteFunction i y)

/-- In balanced local potential, the square kernel has both a diagonal-scale
bound and a size-independent Christoffel–Darboux numerator bound. -/
theorem exists_hermiteProjectionKernel_near_cut_bounds : ∃ C ≥ 0, ∀ n : ℕ, 0 < n → ∀ a : ℝ,
    let T := 2 * (n : ℝ) + 1
    let L := Real.sqrt T
    let g := hermiteModePotential n a
    let d := g / (8 * L)
    L / 4 ≤ a → 4 * T ^ (1 / 3 : ℝ) ≤ g →
      ∀ x ∈ Icc (a - d) (a + d), ∀ y ∈ Icc (a - d) (a + d),
        hermiteProjectionKernel n x y ^ 2 ≤ C * g ∧
        ((x - y) * hermiteProjectionKernel n x y) ^ 2 ≤ C := by
  obtain ⟨B, hB, hEnv⟩ := exists_hermiteFunction_turning_sq_bounds
  refine ⟨32 * B ^ 2, by positivity, ?_⟩
  intro n hn a T L g d ha hg x hx y hy
  let Q := T ^ (1 / 3 : ℝ)
  let R := Real.sqrt g
  have hT : 0 < T := by unfold T; positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hT
  have hQ : 0 < Q := Real.rpow_pos_of_pos hT _
  have hg' : 0 < g := (show 0 < 4 * Q by positivity).trans_le hg
  have hR : 0 < R := Real.sqrt_pos.mpr hg'
  have hRsq : R ^ 2 = g := Real.sq_sqrt hg'.le
  have hLsq : L ^ 2 = T := Real.sq_sqrt hT.le
  have ha₀ : 0 ≤ a := (by positivity : 0 ≤ L / 4).trans ha
  have hgT : g ≤ T := by change T - a ^ 2 ≤ T; linarith only [sq_nonneg a]
  have haL : a ≤ L := by
    apply (sq_le_sq₀ ha₀ hL.le).mp
    rw [hLsq]
    change 0 < T - a ^ 2 at hg'
    linarith only [hg']
  have hD : 0 ≤ d := by unfold d; positivity
  have hdL : d ≤ L / 8 := by
    unfold d
    apply (div_le_iff₀ (show 0 < 8 * L by positivity)).mpr
    nlinarith only [hgT, hLsq]
  have hdR : 2 * d ≤ R := by
    have hRL : R ≤ L := Real.sqrt_le_sqrt hgT
    have hP := mul_le_mul_of_nonneg_left hRL hR.le
    unfold d
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 8 * L by positivity)).mpr
    nlinarith only [hRsq, hP, mul_nonneg hR.le hL.le]
  have hQpow : Q ^ 3 = T := by
    unfold Q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    norm_num
  have hPot (z : ℝ) (hz : z ∈ Icc (a - d) (a + d)) :
      0 ≤ z ∧ g / 2 ≤ hermiteModePotential n z ∧ hermiteModePotential n z ≤ 2 * g := by
    have hz₀ : 0 ≤ z := by linarith only [ha, hdL, hz.1, hL]
    have hDiff : |z - a| ≤ d := abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hSum : 0 ≤ z + a := add_nonneg hz₀ ha₀
    have hWidth : z + a ≤ 3 * L := by linarith only [haL, hdL, hz.2, hL]
    have hq : |hermiteModePotential n z - g| ≤ 3 * L * d := by
      rw [show hermiteModePotential n z - g = -(z - a) * (z + a) by unfold g hermiteModePotential; ring,
        abs_mul, abs_neg, abs_of_nonneg hSum]
      exact (mul_le_mul hDiff hWidth hSum hD).trans_eq (by ring)
    have hEq : 8 * L * d = g := by unfold d; field_simp [hL.ne']
    obtain ⟨h₁, h₂⟩ := abs_le.mp hq
    exact ⟨hz₀, by nlinarith only [h₁, hEq, hg'], by nlinarith only [h₂, hEq, hg']⟩
  have hMode (z : ℝ) (hz : z ∈ Icc (a - d) (a + d)) :
      hermiteFunction n z ^ 2 ≤ 2 * B / R ∧ deriv (hermiteFunction n) z ^ 2 ≤ 6 * B * R ∧
        hermiteProjectionDiagonal n z ≤ 4 * B * R := by
    let q := hermiteModePotential n z
    let r := Real.sqrt q
    obtain ⟨hz₀, hLo, hHi⟩ := hPot z hz
    have hq : 0 < q := (by positivity : 0 < g / 2).trans_le hLo
    have hRlo : R / 2 ≤ r := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hq.le, div_pow, hRsq]
      linarith only [hLo, hg']
    have hRhi : r ≤ 2 * R := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt hq.le, mul_pow, hRsq]
      linarith only [hHi, hg']
    have hTrans : z ^ 2 ≤ q ^ 3 := by
      have hq' : Q ≤ q := by linarith only [hLo, hg, hQ]
      have hPower := pow_le_pow_left₀ hQ.le hq' 3
      rw [hQpow] at hPower
      exact (show z ^ 2 ≤ T by change 0 < T - z ^ 2 at hq; linarith only [hq]).trans hPower
    obtain ⟨hF, hD'⟩ := hEnv n z hz₀ hq hTrans
    have hF' : hermiteFunction n z ^ 2 ≤ 2 * B / R :=
      hF.trans ((div_le_div_of_nonneg_left hB (by positivity) hRlo).trans_eq (by ring))
    have hDD : deriv (hermiteFunction n) z ^ 2 ≤ 6 * B * R :=
      hD'.trans ((mul_le_mul_of_nonneg_left hRhi (by positivity)).trans_eq (by ring))
    refine ⟨hF', hDD, ?_⟩
    rw [hermiteProjectionDiagonal_eq_hermiteFunction_energy hn]
    have hProd : q * hermiteFunction n z ^ 2 ≤ B * r := by
      refine (mul_le_mul_of_nonneg_left hF hq.le).trans_eq ?_
      change q * (B / r) = B * r
      rw [← show r ^ 2 = q from Real.sq_sqrt hq.le]
      field_simp [(Real.sqrt_pos.mpr hq).ne']
    have hDiff : (2 * (n : ℝ) - z ^ 2) * hermiteFunction n z ^ 2 ≤ q * hermiteFunction n z ^ 2 :=
      mul_le_mul_of_nonneg_right (by unfold q hermiteModePotential; linarith) (sq_nonneg _)
    nlinarith only [hD', hProd, hDiff, mul_le_mul_of_nonneg_left hRhi hB]
  obtain ⟨hX, hDX, hRX⟩ := hMode x hx
  obtain ⟨hY, hDY, hRY⟩ := hMode y hy
  have hPosDiag (z : ℝ) : 0 ≤ hermiteProjectionDiagonal n z := by
    change 0 ≤ ∑ i ∈ Finset.range n, hermiteFunction i z * hermiteFunction i z
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hDist : (y - x) ^ 2 ≤ g := by
    have hAbs : |y - x| ≤ 2 * d := abs_le.mpr ⟨by linarith only [hx.2, hy.1], by linarith only [hy.2, hx.1]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) (hAbs.trans hdR) 2
    rwa [sq_abs, hRsq] at h
  constructor
  · refine (hermiteProjectionKernel_sq_le_diagonal_mul n x y).trans ?_
    have h := mul_le_mul hRX hRY (hPosDiag _) (by positivity)
    refine h.trans ?_
    have hEq : (4 * B * R) * (4 * B * R) = 16 * B ^ 2 * g := by rw [← hRsq]; ring
    rw [hEq]
    nlinarith only [mul_nonneg (sq_nonneg B) hg'.le]
  · rw [sub_mul_hermiteProjectionKernel_eq_upperMode]
    refine (sq_sub_add_le_three_sum_squares _ _ _).trans ?_
    have hA : (hermiteFunction n x * deriv (hermiteFunction n) y) ^ 2 ≤ 12 * B ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul hX hDY (sq_nonneg _) (by positivity)).trans_eq ?_
      field_simp [hR.ne']
      ring
    have hB' : (deriv (hermiteFunction n) x * hermiteFunction n y) ^ 2 ≤ 12 * B ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul hDX hY (sq_nonneg _) (by positivity)).trans_eq ?_
      field_simp [hR.ne']
      ring
    have hC : ((y - x) * hermiteFunction n x * hermiteFunction n y) ^ 2 ≤ 4 * B ^ 2 := by
      rw [mul_pow, mul_pow]
      refine (mul_le_mul (mul_le_mul hDist hX (sq_nonneg _) hg'.le) hY (sq_nonneg _) (by positivity)).trans_eq ?_
      rw [← hRsq]
      field_simp [hR.ne']
      ring
    nlinarith only [hA, hB', hC, sq_nonneg B]

end LevyProbe
