module

public import Gaussian.GOEHermiteKernel
import Mathlib.Analysis.Calculus.MeanValue

/-! Common translation of the finite Hermite projection kernel in the GOE flow argument. -/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped BigOperators Interval

namespace LevyProbe

private def hermiteProjectionBoundary (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) / 2) *
    (hermiteFunction n x * hermiteFunction (n - 1) y +
      hermiteFunction (n - 1) x * hermiteFunction n y)

private theorem hasDerivAt_hermiteShift (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun z => hermiteFunction n (x + z))
      (Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) (x + t) -
        Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) (x + t)) t := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (hasDerivAt_hermiteFunction n (x + t)).comp t ((hasDerivAt_id t).const_add x)

private theorem hasDerivAt_hermiteProductShift (n : ℕ) (x y t : ℝ) :
    HasDerivAt (fun z => hermiteFunction n (x + z) * hermiteFunction n (y + z))
      (hermiteProjectionBoundary n (x + t) (y + t) -
        hermiteProjectionBoundary (n + 1) (x + t) (y + t)) t := by
  convert (hasDerivAt_hermiteShift n x t).mul (hasDerivAt_hermiteShift n y t) using 1
  simp only [hermiteProjectionBoundary, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

/-- `universalityperturbation2`: a common translation of the finite Hermite projection
differentiates to its single uncancelled top-mode boundary term. -/
theorem hasDerivAt_hermiteProjectionKernel_translate (n : ℕ) (x y t : ℝ) :
    HasDerivAt (fun z => ∑ j ∈ Finset.range n, hermiteFunction j (x + z) * hermiteFunction j (y + z))
      (-(Real.sqrt ((n : ℝ) / 2) *
        (hermiteFunction n (x + t) * hermiteFunction (n - 1) (y + t) +
          hermiteFunction (n - 1) (x + t) * hermiteFunction n (y + t)))) t := by
  change HasDerivAt _ (-hermiteProjectionBoundary n (x + t) (y + t)) t
  induction n with
  | zero => simpa [hermiteProjectionBoundary] using (hasDerivAt_const t (0 : ℝ))
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    convert ih.add (hasDerivAt_hermiteProductShift n x y t) using 1
    ring

/-- Two Hermite modes with indices near or above the scaling size have a bounded scaled product. -/
theorem abs_scaled_hermiteProduct_le {n j k : ℕ} (hj : n ≤ j + 1) (hk : n ≤ k + 1)
    {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |Real.sqrt ((n : ℝ) / 2) * (hermiteFunction j x * hermiteFunction k y)| ≤
      8 * hermiteFunction 0 0 ^ 2 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  let R := Real.sqrt (n : ℝ)
  let C := hermiteFunction 0 0 ^ 2
  have hR : 0 < R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hsize (l : ℕ) (hl : n ≤ l + 1) {z : ℝ} (hz : |z| ≤ 1 / 2) :
      hermiteFunction l z ^ 2 ≤ 8 * C / R := by
    refine (hermiteFunction_local_sq_bounds l hz).1.trans ?_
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
    _ = 8 * C := by field_simp

private theorem abs_hermiteProjectionBoundary_le {n : ℕ} {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteProjectionBoundary n x y| ≤ 16 * hermiteFunction 0 0 ^ 2 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [hermiteProjectionBoundary]
  have hprev : n ≤ n - 1 + 1 := by omega
  unfold hermiteProjectionBoundary
  rw [mul_add]
  have h₁ := abs_scaled_hermiteProduct_le (n := n) (j := n) (k := n - 1) (by omega) hprev hx hy
  have h₂ := abs_scaled_hermiteProduct_le (n := n) (j := n - 1) (k := n) hprev (by omega) hx hy
  exact (abs_add_le _ _).trans (by linarith)

/-- `universalityperturbation2`: the finite projection varies at bounded speed under
common translations that stay in the central oscillator window. -/
theorem abs_hermiteProjectionKernel_translate_sub_le (n : ℕ) (x y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, |x + t| ≤ 1 / 2) (hy : ∀ t ∈ Icc a b, |y + t| ≤ 1 / 2) :
    |(∑ j ∈ Finset.range n, hermiteFunction j (x + b) * hermiteFunction j (y + b)) -
       (∑ j ∈ Finset.range n, hermiteFunction j (x + a) * hermiteFunction j (y + a))| ≤
      (16 * hermiteFunction 0 0 ^ 2) * (b - a) := by
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t ∈ Icc a b) => (hasDerivAt_hermiteProjectionKernel_translate n x y t).hasDerivWithinAt)
    (fun t (ht : t ∈ Ico a b) => by
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_hermiteProjectionBoundary_le (hx t (Ico_subset_Icc_self ht)) (hy t (Ico_subset_Icc_self ht)))
    b ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs] using hbound


/-- The even Hermite rank correction is bounded linearly by the primitive endpoint. -/
theorem abs_hermiteS_correction_le {n : ℕ} {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x * hermitePrimitive n y| ≤
      (8 * hermiteFunction 0 0 ^ 2) * |y| := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
    positivity
  unfold hermitePrimitive
  rw [← intervalIntegral.integral_const_mul]
  simpa only [Real.norm_eq_abs, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (f := fun t => Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x * hermiteFunction n t)
      (C := 8 * hermiteFunction 0 0 ^ 2) (fun t ht => by
        obtain ⟨hyl, hyu⟩ := abs_le.mp hy
        have htu := uIoc_subset_uIcc ht
        have ht' : |t| ≤ 1 / 2 :=
          abs_le.mpr ⟨(le_min (by norm_num) hyl).trans htu.1,
            htu.2.trans (max_le (by norm_num) hyu)⟩
        rw [Real.norm_eq_abs, mul_assoc]
        exact abs_scaled_hermiteProduct_le (n := n) (by omega) (by omega) hx ht'))

/-- `universalityperturbation2`: the scalar even-size GOE Hermite block has a uniform
translation estimate in the central oscillator window. The last two terms bound the
rank-one correction at the two endpoints. -/
theorem abs_goeHermiteS_translate_sub_le (n : ℕ) (x y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, |x + t| ≤ 1 / 2) (hy : ∀ t ∈ Icc a b, |y + t| ≤ 1 / 2) :
    |goeHermiteS n (x + b) (y + b) - goeHermiteS n (x + a) (y + a)| ≤
      (16 * hermiteFunction 0 0 ^ 2) * (b - a) +
        (8 * hermiteFunction 0 0 ^ 2) * (|y + b| + |y + a|) := by
  let P (t : ℝ) := ∑ j ∈ Finset.range n, hermiteFunction j (x + t) * hermiteFunction j (y + t)
  let Q (t : ℝ) := Real.sqrt ((n : ℝ) / 2) *
    hermiteFunction (n - 1) (x + t) * hermitePrimitive n (y + t)
  change |P b + Q b - (P a + Q a)| ≤ _
  have hP : |P b - P a| ≤ (16 * hermiteFunction 0 0 ^ 2) * (b - a) :=
    abs_hermiteProjectionKernel_translate_sub_le n x y hab hx hy
  have hQ (t : ℝ) (ht : t ∈ Icc a b) :
      |Q t| ≤ (8 * hermiteFunction 0 0 ^ 2) * |y + t| :=
    abs_hermiteS_correction_le (hx t ht) (hy t ht)
  calc
    _ = |(P b - P a) + (Q b - Q a)| := by congr 1; ring
    _ ≤ |P b - P a| + (|Q b| + |Q a|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by linarith [hQ b ⟨hab, le_rfl⟩, hQ a ⟨le_rfl, hab⟩]


private def hermiteProjectionDerivativeBoundary (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) / 2) *
    (hermiteFunction n x * deriv (hermiteFunction (n - 1)) y +
      hermiteFunction (n - 1) x * deriv (hermiteFunction n) y)

private theorem hasDerivAt_hermiteDerivShift (n : ℕ) (y t : ℝ) :
    HasDerivAt (fun z => deriv (hermiteFunction n) (y + z))
      (Real.sqrt ((n : ℝ) / 2) * deriv (hermiteFunction (n - 1)) (y + t) -
        Real.sqrt (((n : ℝ) + 1) / 2) * deriv (hermiteFunction (n + 1)) (y + t)) t := by
  have hs (j : ℕ) : HasDerivAt (fun z => hermiteFunction j (y + z))
      (deriv (hermiteFunction j) (y + t)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_hermiteFunction j (y + t)).differentiableAt.hasDerivAt.comp t
        ((hasDerivAt_id t).const_add y)
  convert (((hs (n - 1)).const_mul (Real.sqrt ((n : ℝ) / 2))).sub
    ((hs (n + 1)).const_mul (Real.sqrt (((n : ℝ) + 1) / 2)))) using 1
  exact funext fun z => deriv_hermiteFunction n (y + z)

private theorem hasDerivAt_hermiteDerivativeProductShift (n : ℕ) (x y t : ℝ) :
    HasDerivAt (fun z => hermiteFunction n (x + z) * deriv (hermiteFunction n) (y + z))
      (hermiteProjectionDerivativeBoundary n (x + t) (y + t) -
        hermiteProjectionDerivativeBoundary (n + 1) (x + t) (y + t)) t := by
  convert (hasDerivAt_hermiteShift n x t).mul (hasDerivAt_hermiteDerivShift n y t) using 1
  simp only [hermiteProjectionDerivativeBoundary, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

/-- `universalityperturbation2`: simultaneous translation of the right derivative of
the finite Hermite projection also reduces to its top-mode boundary term. -/
theorem hasDerivAt_hermiteProjectionKernelDerivative_translate (n : ℕ) (x y t : ℝ) :
    HasDerivAt (fun z => ∑ j ∈ Finset.range n,
      hermiteFunction j (x + z) * deriv (hermiteFunction j) (y + z))
      (-(Real.sqrt ((n : ℝ) / 2) *
        (hermiteFunction n (x + t) * deriv (hermiteFunction (n - 1)) (y + t) +
          hermiteFunction (n - 1) (x + t) * deriv (hermiteFunction n) (y + t)))) t := by
  change HasDerivAt _ (-hermiteProjectionDerivativeBoundary n (x + t) (y + t)) t
  induction n with
  | zero => simpa [hermiteProjectionDerivativeBoundary] using (hasDerivAt_const t (0 : ℝ))
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    convert ih.add (hasDerivAt_hermiteDerivativeProductShift n x y t) using 1
    ring

private theorem abs_hermiteProductDeriv_le {n j k : ℕ} (hn : 0 < n) (hj : n ≤ j + 1) (hk : k ≤ n)
    {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteFunction j x * deriv (hermiteFunction k) y| ≤ 8 * hermiteFunction 0 0 ^ 2 := by
  let R := Real.sqrt (n : ℝ)
  let C := hermiteFunction 0 0 ^ 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hF : hermiteFunction j x ^ 2 ≤ 8 * C / R := by
    refine (hermiteFunction_local_sq_bounds j hx).1.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) hR (Real.sqrt_le_sqrt ?_)
    exact_mod_cast hj
  have hD : deriv (hermiteFunction k) y ^ 2 ≤ 8 * C * R := by
    have hk₁ : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hroot : Real.sqrt ((k : ℝ) + 1) ≤ 2 * R := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      have hR₂ : R ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith only [hR₂, hk₁, hn₁]
    exact (hermiteFunction_local_sq_bounds k hy).2.trans
      ((mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 4 * C)).trans_eq (by ring))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]
  refine (mul_le_mul hF hD (sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp [hR.ne']
  dsimp [C]
  ring

private theorem abs_hermiteProjectionDerivativeBoundary_le {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteProjectionDerivativeBoundary n x y| ≤
      (16 * hermiteFunction 0 0 ^ 2) * Real.sqrt n := by
  have h₁ := abs_hermiteProductDeriv_le (j := n) (k := n - 1) hn (by omega) (by omega) hx hy
  have h₂ := abs_hermiteProductDeriv_le (j := n - 1) (k := n) hn (by omega) (by omega) hx hy
  have hroot : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold hermiteProjectionDerivativeBoundary
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt n * (16 * hermiteFunction 0 0 ^ 2) :=
      mul_le_mul hroot ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- `universalityperturbation2`: the differentiated even-size GOE Hermite block has
a translation bound with a square-root size factor, before microscopic scaling. -/
theorem abs_goeHermiteSD_translate_sub_le {n : ℕ} (hn : 0 < n) (x y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, |x + t| ≤ 1 / 2) (hy : ∀ t ∈ Icc a b, |y + t| ≤ 1 / 2) :
    |goeHermiteSD n (x + b) (y + b) - goeHermiteSD n (x + a) (y + a)| ≤
      ((16 * hermiteFunction 0 0 ^ 2) * Real.sqrt n) * (b - a) +
        16 * hermiteFunction 0 0 ^ 2 := by
  let P (t : ℝ) := ∑ j ∈ Finset.range n, hermiteFunction j (x + t) * deriv (hermiteFunction j) (y + t)
  let Q (t : ℝ) := Real.sqrt ((n : ℝ) / 2) *
    (hermiteFunction (n - 1) (x + t) * hermiteFunction n (y + t))
  have hP : |P b - P a| ≤ ((16 * hermiteFunction 0 0 ^ 2) * Real.sqrt n) * (b - a) := by
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc a b) => (hasDerivAt_hermiteProjectionKernelDerivative_translate n x y t).hasDerivWithinAt)
      (fun t (ht : t ∈ Ico a b) => by
        rw [Real.norm_eq_abs, abs_neg]
        exact abs_hermiteProjectionDerivativeBoundary_le hn
          (hx t (Ico_subset_Icc_self ht)) (hy t (Ico_subset_Icc_self ht)))
      b ⟨hab, le_rfl⟩
  have hQ (t : ℝ) (ht : t ∈ Icc a b) : |Q t| ≤ 8 * hermiteFunction 0 0 ^ 2 :=
    abs_scaled_hermiteProduct_le (by omega) (by omega) (hx t ht) (hy t ht)
  calc
    _ = |(P b - P a) + (Q b - Q a)| := by
      rw [← abs_neg]
      congr 1
      dsimp [goeHermiteSD, P, Q]
      ring
    _ ≤ |P b - P a| + (|Q b| + |Q a|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by linarith [hQ b ⟨hab, le_rfl⟩, hQ a ⟨le_rfl, hab⟩]

/-- `universalityperturbation2`: simultaneous translation of the integrated block
costs the scalar translation bound times the unchanged interval length. -/
theorem abs_goeHermiteIS_translate_sub_le (n : ℕ) (x y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, |x + t| ≤ 1 / 2) (hy : ∀ t ∈ Icc a b, |y + t| ≤ 1 / 2) :
    |goeHermiteIS n (x + b) (y + b) - goeHermiteIS n (x + a) (y + a)| ≤
      ((16 * hermiteFunction 0 0 ^ 2) * (b - a) +
        (8 * hermiteFunction 0 0 ^ 2) * (|y + b| + |y + a|)) * |x - y| := by
  have hcont (t : ℝ) : Continuous (fun u => goeHermiteS n (u + t) (y + t)) := by
    unfold goeHermiteS
    have hshift (j : ℕ) : Continuous (fun u : ℝ => hermiteFunction j (u + t)) :=
      (continuous_hermiteFunction j).comp (continuous_id.add continuous_const)
    exact (continuous_finsetSum _ fun j _ => (hshift j).mul continuous_const).add
      ((continuous_const.mul (hshift (n - 1))).mul continuous_const)
  unfold goeHermiteIS
  rw [← intervalIntegral.integral_comp_add_right (fun u => goeHermiteS n u (y + b)) b,
    ← intervalIntegral.integral_comp_add_right (fun u => goeHermiteS n u (y + a)) a,
    ← intervalIntegral.integral_sub ((hcont b).intervalIntegrable y x) ((hcont a).intervalIntegrable y x)]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := fun u => goeHermiteS n (u + b) (y + b) - goeHermiteS n (u + a) (y + a))
      (C := (16 * hermiteFunction 0 0 ^ 2) * (b - a) +
        (8 * hermiteFunction 0 0 ^ 2) * (|y + b| + |y + a|)) (fun u hu => by
        rw [Real.norm_eq_abs]
        refine abs_goeHermiteS_translate_sub_le n u y hab (fun t ht => ?_) hy
        have hu' := uIoc_subset_uIcc hu
        obtain ⟨hx₀, hx₁⟩ := abs_le.mp (hx t ht)
        obtain ⟨hy₀, hy₁⟩ := abs_le.mp (hy t ht)
        have hlo : -(1 / 2) - t ≤ min y x := le_min (by linarith) (by linarith)
        have hhi : max y x ≤ 1 / 2 - t := max_le (by linarith) (by linarith)
        exact abs_le.mpr ⟨by linarith [hlo.trans hu'.1], by linarith [hu'.2.trans hhi]⟩))

end LevyProbe
