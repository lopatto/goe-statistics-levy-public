module

public import Gaussian.GOEHermiteKernel
public import Gaussian.GOEMinor

/-! The normalized even-GOE Hermite kernel at the origin and its determinant scaling. -/

@[expose] public section

noncomputable section

open Filter Matrix TauCeti
open scoped BigOperators Topology

namespace LevyProbe

/-- `universalityperturbation3`: the antisymmetric sign term in the even GOE kernel. -/
def goeKernelSign (x y : ℝ) : ℝ := if y < x then 1 / 2 else if x < y then -(1 / 2) else 0

private theorem abs_goeKernelSign_le (x y : ℝ) : |goeKernelSign x y| ≤ 1 / 2 := by
  unfold goeKernelSign
  split_ifs <;> norm_num

private theorem goeKernelSign_mul {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    goeKernelSign (a * x) (a * y) = goeKernelSign x y := by
  simp only [goeKernelSign, mul_lt_mul_iff_of_pos_left ha]

/-- `gapscorrelations`: displacement of the oscillator coordinate at unit unfolded displacement. -/
def goeHermiteMicroscopicScale (n : ℕ) : ℝ := Real.pi / Real.sqrt (2 * (n : ℝ))

theorem goeHermiteMicroscopicScale_pos {n : ℕ} (hn : 0 < n) : 0 < goeHermiteMicroscopicScale n := by
  unfold goeHermiteMicroscopicScale
  exact div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

/-- `gapscorrelations`: `√(n/2) λ` in oscillator coordinates is `n ρ_sc(0) λ` unfolded. -/
theorem goeHermiteMicroscopicScale_mul_unfolding {n : ℕ} (hn : 0 < n) :
    goeHermiteMicroscopicScale n * ((n : ℝ) * semicircleDensity 0) = Real.sqrt ((n : ℝ) / 2) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hroot := Real.sqrt_pos.mpr (show 0 < 2 * (n : ℝ) by positivity)
  have hproduct : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ)) = n := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (n : ℝ) / 2 * (2 * (n : ℝ)) = (n : ℝ) ^ 2 by ring, Real.sqrt_sq hn₀.le]
  rw [goeHermiteMicroscopicScale, semicircleDensity_zero]
  field_simp [hroot.ne', Real.pi_ne_zero]
  nlinarith only [hproduct]

/-- `universalityperturbation3`: the oscillator displacement is bounded by `π / √n`. -/
theorem goeHermiteMicroscopicScale_mul_sqrt_le {n : ℕ} (hn : 0 < n) :
    goeHermiteMicroscopicScale n * Real.sqrt n ≤ Real.pi := by
  have hroot : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold goeHermiteMicroscopicScale
  rw [div_mul_eq_mul_div, div_le_iff₀ hroot]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])) Real.pi_pos.le

/-- `universalityperturbation3`: every fixed unfolded interval lies in the central Hermite window
for all sufficiently large sizes. -/
theorem eventually_goeHermiteMicroscopicScale_small {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, goeHermiteMicroscopicScale n * R ≤ 1 / 2 := by
  have hn : ∀ᶠ n : ℕ in atTop, (2 * Real.pi * R) ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hn, eventually_gt_atTop (0 : ℕ)] with n hb hn₀
  have hs : 2 * Real.pi * R ≤ Real.sqrt (2 * (n : ℝ)) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr := Real.sqrt_pos.mpr (show 0 < 2 * (n : ℝ) by positivity)
  unfold goeHermiteMicroscopicScale
  rw [div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith

/-- `universalityperturbation3`: even GOE matrix kernel on the Hermite oscillator coordinates. -/
def goeHermiteRawKernel (n : ℕ) (x y : ℝ) (p q : Fin 2) : ℝ :=
  if p = 0 then
    if q = 0 then goeHermiteS n x y else goeHermiteSD n x y
  else
    if q = 0 then goeHermiteIS n x y - goeKernelSign x y else goeHermiteS n y x

/-- `universalityperturbation3`: the same kernel in unfolded variables, with the conventional
block diagonal conjugation that balances the derivative and primitive. -/
def goeHermiteUnfoldedKernel (n : ℕ) (x y : ℝ) (p q : Fin 2) : ℝ :=
  let d := goeHermiteMicroscopicScale n
  if p = 0 then
    if q = 0 then d * goeHermiteS n (d * x) (d * y)
    else d ^ 2 * goeHermiteSD n (d * x) (d * y)
  else
    if q = 0 then goeHermiteIS n (d * x) (d * y) - goeKernelSign x y
    else d * goeHermiteS n (d * y) (d * x)

/-- `universalityperturbation3`: compact uniform envelope for the four unfolded kernel entries. -/
def goeHermiteUnfoldedKernelBound (R : ℝ) : ℝ :=
  20 * hermiteFunction 0 0 ^ 2 * Real.pi + 14 * hermiteFunction 0 0 ^ 2 * Real.pi ^ 2 +
    (40 * hermiteFunction 0 0 ^ 2 * Real.pi * R + 1 / 2)

/-- `universalityperturbation3`: the unfolded even-GOE kernel is bounded uniformly on a compact square. -/
theorem norm_goeHermiteUnfoldedKernel_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (hcenter : goeHermiteMicroscopicScale n * R ≤ 1 / 2)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (p q : Fin 2) :
    ‖goeHermiteUnfoldedKernel n x y p q‖ ≤ goeHermiteUnfoldedKernelBound R := by
  let d := goeHermiteMicroscopicScale n
  let C := hermiteFunction 0 0 ^ 2
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hC : 0 ≤ C := sq_nonneg _
  have hds : d * Real.sqrt n ≤ Real.pi := goeHermiteMicroscopicScale_mul_sqrt_le hn
  have hd₂ : d ^ 2 * (n : ℝ) ≤ Real.pi ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ d * Real.sqrt n) hds 2
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using h
  have hx' : |d * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hx hd.le).trans hcenter
  have hy' : |d * y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hy hd.le).trans hcenter
  have hS {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      |d * goeHermiteS n u v| ≤ 20 * C * Real.pi := by
    rw [abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (abs_goeHermiteS_le n hu hv) hd.le).trans ?_
    have h := mul_le_mul_of_nonneg_left hds (show 0 ≤ 20 * C by positivity)
    dsimp [C]
    linarith only [h]
  have hSD : |d ^ 2 * goeHermiteSD n (d * x) (d * y)| ≤ 14 * C * Real.pi ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
    refine (mul_le_mul_of_nonneg_left (abs_goeHermiteSD_le hn hx' hy') (sq_nonneg d)).trans ?_
    have h := mul_le_mul_of_nonneg_left hd₂ (show 0 ≤ 14 * C by positivity)
    dsimp [C]
    linarith only [h]
  have habs : |d * x - d * y| ≤ d * (2 * R) := by
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have h := abs_sub_le x 0 y
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith only [h, hx, hy]
  have hIS : |goeHermiteIS n (d * x) (d * y) - goeKernelSign x y| ≤ 40 * C * Real.pi * R + 1 / 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_goeKernelSign_le _ _))
    refine (abs_goeHermiteIS_le n hx' hy').trans ?_
    have h : 20 * C * Real.sqrt n * |d * x - d * y| ≤ 20 * C * Real.sqrt n * (d * (2 * R)) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have h' := mul_le_mul_of_nonneg_left hds (show 0 ≤ 40 * C * R by positivity)
    dsimp [C] at *
    nlinarith only [h, h']
  have h₁ : 0 ≤ 20 * C * Real.pi := by positivity
  have h₂ : 0 ≤ 14 * C * Real.pi ^ 2 := by positivity
  have h₃ : 0 ≤ 40 * C * Real.pi * R + 1 / 2 := by positivity
  fin_cases p <;> fin_cases q
  · simpa [goeHermiteUnfoldedKernel, Real.norm_eq_abs] using
      (hS hx' hy').trans (show 20 * C * Real.pi ≤ goeHermiteUnfoldedKernelBound R by
        dsimp [goeHermiteUnfoldedKernelBound, C]; linarith)
  · simpa [goeHermiteUnfoldedKernel, Real.norm_eq_abs] using
      hSD.trans (show 14 * C * Real.pi ^ 2 ≤ goeHermiteUnfoldedKernelBound R by
        dsimp [goeHermiteUnfoldedKernelBound, C]; linarith)
  · simpa [goeHermiteUnfoldedKernel, Real.norm_eq_abs] using
      hIS.trans (show 40 * C * Real.pi * R + 1 / 2 ≤ goeHermiteUnfoldedKernelBound R by
        dsimp [goeHermiteUnfoldedKernelBound, C]; linarith)
  · simpa [goeHermiteUnfoldedKernel, Real.norm_eq_abs] using
      (hS hy' hx').trans (show 20 * C * Real.pi ≤ goeHermiteUnfoldedKernelBound R by
        dsimp [goeHermiteUnfoldedKernelBound, C]; linarith)

/-- `universalityperturbation3`: the square of the correlation density rescales by `d^(2k)`.
The balancing diagonal conjugation does not change the determinant. -/
theorem det_goeHermiteUnfoldedKernel {n k : ℕ} (hn : 0 < n) (a : Fin k → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin k × Fin 2 => goeHermiteUnfoldedKernel n (a i.1) (a j.1) i.2 j.2) =
      goeHermiteMicroscopicScale n ^ (2 * k) * Matrix.det (Matrix.of fun i j : Fin k × Fin 2 =>
        goeHermiteRawKernel n (goeHermiteMicroscopicScale n * a i.1)
          (goeHermiteMicroscopicScale n * a j.1) i.2 j.2) := by
  classical
  let d := goeHermiteMicroscopicScale n
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  let b : Fin k × Fin 2 → ℝ := fun i => if i.2 = 0 then d else 1
  let A : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
    Matrix.of fun i j => goeHermiteRawKernel n (d * a i.1) (d * a j.1) i.2 j.2
  have hmat : (Matrix.of fun i j : Fin k × Fin 2 => goeHermiteUnfoldedKernel n (a i.1) (a j.1) i.2 j.2) =
        Matrix.diagonal b * (d • A) * Matrix.diagonal (fun i => (b i)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rcases i with ⟨i, p⟩
    rcases j with ⟨j, q⟩
    fin_cases p <;> fin_cases q <;>
      simp [goeHermiteUnfoldedKernel, goeHermiteRawKernel, d, b, A, goeKernelSign_mul hd] <;>
      field_simp [show goeHermiteMicroscopicScale n ≠ 0 from hd.ne']
  have hprod : (∏ i : Fin k × Fin 2, b i) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by dsimp [b]; split_ifs <;> positivity)
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_smul, Finset.prod_inv_distrib, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  change (∏ i : Fin k × Fin 2, b i) * (d ^ (k * 2) * A.det) * (∏ i : Fin k × Fin 2, b i)⁻¹ =
    d ^ (2 * k) * A.det
  rw [Nat.mul_comm k 2]
  field_simp [hprod]

end LevyProbe
