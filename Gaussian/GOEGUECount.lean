module

public import Gaussian.GOEAndreief
public import Gaussian.GOEHermiteSign
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Exponential

/-! Compact interval count estimates for the Gaussian unitary eigenvalue density. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti Unitary
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation3`: first `n` Hermite functions evaluated at `n` coordinates. -/
def hermiteEvaluationMatrix (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  evaluationMatrix (fun i : Fin n => hermiteFunction i) x

/-- `universalityperturbation3`: Gaussian unitary eigenvalue density, with unordered
coordinates on the oscillator scale. -/
def gueOscillatorDensity (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (hermiteEvaluationMatrix n x).det ^ 2 / (n.factorial : ℝ)

/-- `universalityperturbation3`: the Gram matrix of the first `n` Hermite functions restricted
 to a measurable set. -/
def hermiteRestrictionGram (n : ℕ) (s : Set ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in s, hermiteFunction i t * hermiteFunction j t

private theorem det_one_add_posSemidef_le_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : (1 + A).det ≤ Real.exp A.trace := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal hA.isHermitian.eigenvalues
  have hdiag : A = conjStarAlgAut ℝ _ U D := hA.isHermitian.spectral_theorem
  have hconj : (1 : Matrix ι ι ℝ) + A = conjStarAlgAut ℝ _ U (1 + D) := by
    rw [map_add, map_one, ← hdiag]
  have hdet : (1 + A).det = ∏ i, (1 + hA.isHermitian.eigenvalues i) := by
    rw [hconj, conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.det_mul, Matrix.det_mul]
    have hU : (star U).val * U.val = (1 : Matrix ι ι ℝ) := Unitary.coe_star_mul_self U
    calc
      _ = (1 + D).det * (star U).val.det * U.val.det := by ring
      _ = (1 + D).det := by rw [mul_assoc, ← Matrix.det_mul, hU, Matrix.det_one, mul_one]
      _ = _ := by
        rw [show (1 : Matrix ι ι ℝ) + D = diagonal (fun i => 1 + hA.isHermitian.eigenvalues i) by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_add], Matrix.det_diagonal]

  rw [hdet, hA.isHermitian.trace_eq_sum_eigenvalues]
  exact Real.prod_one_add_le_exp_sum _ hA.eigenvalues_nonneg

/-- `universalityperturbation3`: a restriction Gram matrix is positive semidefinite. -/
theorem hermiteRestrictionGram_posSemidef (n : ℕ) (s : Set ℝ) : (hermiteRestrictionGram n s).PosSemidef := by
  have hherm : (hermiteRestrictionGram n s).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, hermiteRestrictionGram, Matrix.of_apply, mul_comm]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm
  intro v
  let f (i j : Fin n) (t : ℝ) := v i * (v j * (hermiteFunction i t * hermiteFunction j t))
  have hfg (i j : Fin n) : Integrable (f i j) (volume.restrict s) :=
    ((integrable_hermiteFunction_mul i j).const_mul (v j)).const_mul (v i) |>.integrableOn
  have hQ (t : ℝ) : (∑ i, ∑ j, f i j t) = (∑ i, v i * hermiteFunction i t) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [f]; ring
  simp only [dotProduct, mulVec, star_trivial, hermiteRestrictionGram, Matrix.of_apply]
  simp_rw [Finset.mul_sum]
  have houter (i j : Fin n) : v i * ((∫ t in s, hermiteFunction i t * hermiteFunction j t) * v j) =
      ∫ t in s, f i j t := by
    simp only [f, integral_const_mul]
    ring
  simp_rw [houter]
  have hinner (i : Fin n) : (∑ j : Fin n, ∫ t in s, f i j t) = ∫ t in s, ∑ j : Fin n, f i j t :=
    (integral_finsetSum _ (fun j _ => hfg i j)).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfg i j))]
  simp_rw [hQ]
  exact integral_nonneg fun _ => sq_nonneg _

/-- The number of coordinates in a set, counted with multiplicity. -/
def coordinateCount {n : ℕ} (s : Set ℝ) (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x i ∈ s).card

private theorem pow_coordinateCount_eq_prod {n : ℕ} (z : ℝ) (s : Set ℝ) (x : Fin n → ℝ) :
    z ^ coordinateCount s x = ∏ i : Fin n, (1 + (z - 1) * s.indicator (fun _ => (1 : ℝ)) (x i)) := by
  classical
  unfold coordinateCount
  rw [← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : x i ∈ s
  · simp [hi]
  · simp [hi]

private theorem det_evaluationMatrix_mul_weight {n : ℕ} (f : Fin n → ℝ → ℝ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) :
    (evaluationMatrix (fun i t => f i t * w t) x).det =
      (evaluationMatrix f x).det * ∏ i, w (x i) := by
  have hm : evaluationMatrix (fun i t => f i t * w t) x =
      evaluationMatrix f x * diagonal (fun i => w (x i)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]

/-- `universalityperturbation3`: the exact probability generating integral of the unitary
count against its unordered Hermite determinant density. -/
theorem integral_pow_coordinateCount_gueOscillatorDensity (n : ℕ) (z : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫ x : Fin n → ℝ, z ^ coordinateCount s x * gueOscillatorDensity n x) =
      (1 + (z - 1) • hermiteRestrictionGram n s).det := by
  let w (x : ℝ) : ℝ := 1 + (z - 1) * s.indicator (fun _ => (1 : ℝ)) x
  let f (i : Fin n) := hermiteFunction i
  have hfg (i j : Fin n) : (fun x => f i x * (f j x * w x)) =
      (fun x => f i x * f j x + (z - 1) * s.indicator (fun x => f i x * f j x) x) := by
    funext x
    by_cases hx : x ∈ s
    · simp [w, hx]
      ring
    · simp [w, hx]
  have hInt (i j : Fin n) : Integrable (fun x => f i x * (f j x * w x)) := by
    rw [hfg]
    have h := integrable_hermiteFunction_mul i j
    exact h.add ((h.indicator hs).const_mul _)
  have hmat : (Matrix.of fun j i : Fin n => ∫ x, f i x * (f j x * w x)) =
      1 + (z - 1) • hermiteRestrictionGram n s := by
    ext j i
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hermiteRestrictionGram]
    rw [hfg, integral_add (integrable_hermiteFunction_mul i j)
      (((integrable_hermiteFunction_mul i j).indicator hs).const_mul _), integral_const_mul,
      integral_hermiteFunction_mul_hermiteFunction, integral_indicator hs, Matrix.one_apply]
    simp only [Fin.val_inj, eq_comm, mul_comm]
  have hpoint (x : Fin n → ℝ) : z ^ coordinateCount s x * gueOscillatorDensity n x =
      ((n.factorial : ℝ)⁻¹) * ((evaluationMatrix f x).det * (evaluationMatrix (fun i t => f i t * w t) x).det) := by
    rw [pow_coordinateCount_eq_prod, det_evaluationMatrix_mul_weight]
    unfold gueOscillatorDensity hermiteEvaluationMatrix
    change (∏ i : Fin n, w (x i)) * _ = _
    dsimp [f]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  change (n.factorial : ℝ)⁻¹ * (∫ x : Fin n → ℝ, (evaluationMatrix f x).det *
    (evaluationMatrix (fun i t => f i t * w t) x).det ∂(Measure.pi fun _ : Fin n => volume)) = _
  rw [integral_det_evaluationMatrix_mul f (fun i t => f i t * w t) hInt, hmat, Fintype.card_fin,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- `universalityperturbation3`: the exact exponential generating integral of the unitary
count at base two, used for the local moments. -/
theorem integral_two_pow_coordinateCount_gueOscillatorDensity (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x : Fin n → ℝ, (2 : ℝ) ^ coordinateCount s x * gueOscillatorDensity n x) =
      (1 + hermiteRestrictionGram n s).det := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_smul] using
    integral_pow_coordinateCount_gueOscillatorDensity n 2 hs

/-- `universalityperturbation3`: the unordered Hermite density has total mass one. -/
theorem integral_gueOscillatorDensity (n : ℕ) : (∫ x, gueOscillatorDensity n x) = 1 := by
  have h := integral_two_pow_coordinateCount_gueOscillatorDensity n (s := ∅) MeasurableSet.empty
  have hgram : hermiteRestrictionGram n ∅ = 0 := by ext; simp [hermiteRestrictionGram]
  simpa [coordinateCount, hgram] using h

/-- `universalityperturbation3`: the exponential count integral is bounded by the exponential
of the trace of the Hermite restriction Gram matrix. -/
theorem integral_two_pow_coordinateCount_gueOscillatorDensity_le (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x : Fin n → ℝ, (2 : ℝ) ^ coordinateCount s x * gueOscillatorDensity n x) ≤
      Real.exp (hermiteRestrictionGram n s).trace := by
  rw [integral_two_pow_coordinateCount_gueOscillatorDensity n hs]
  exact det_one_add_posSemidef_le_exp_trace (hermiteRestrictionGram_posSemidef n s)

/-- `universalityperturbation3`: the trace of the interval restriction is at most the
interval length times the central projection-kernel bound. -/
theorem trace_hermiteRestrictionGram_Icc_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    (hermiteRestrictionGram n (Icc (-r) r)).trace ≤
      (2 * r) * (16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n) := by
  let s := Icc (-r) r
  let C := 16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n
  have hInt (i : Fin n) : IntegrableOn (fun t => hermiteFunction i t * hermiteFunction i t) s :=
    (integrable_hermiteFunction_mul i i).integrableOn
  have htrace : (hermiteRestrictionGram n s).trace =
      ∫ t in s, ∑ i : Fin n, hermiteFunction i t * hermiteFunction i t := by
    simp only [Matrix.trace, Matrix.diag, hermiteRestrictionGram, Matrix.of_apply]
    exact (integral_finsetSum _ (fun i _ => hInt i)).symm
  have hpoint (t : ℝ) (ht : t ∈ s) : (∑ i : Fin n, hermiteFunction i t * hermiteFunction i t) ≤ C := by
    have ht' : |t| ≤ 1 / 2 := (abs_le.mpr ht).trans hr'
    have h := abs_hermiteProjectionKernel_le n ht' ht'
    rw [← Fin.sum_univ_eq_sum_range (fun i => hermiteFunction i t * hermiteFunction i t)] at h
    exact (le_abs_self _).trans h
  change (hermiteRestrictionGram n s).trace ≤ (2 * r) * C
  rw [htrace]
  calc
    _ ≤ ∫ _ in s, C := setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hInt i))
      (integrableOn_const (by simp [s, Real.volume_Icc])) measurableSet_Icc hpoint
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring

/-- `universalityperturbation3`: on the oscillator image of a fixed unfolded interval,
the Gaussian unitary count has uniformly bounded exponential moments. -/
theorem eventually_integral_two_pow_coordinateCount_gueOscillatorDensity_le {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, (∫ x : Fin n → ℝ,
      (2 : ℝ) ^ coordinateCount (Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)) x *
        gueOscillatorDensity n x) ≤ Real.exp (32 * R * hermiteFunction 0 0 ^ 2 * Real.pi) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_goeHermiteMicroscopicScale_small hR] with n hn hc
  let d := goeHermiteMicroscopicScale n
  have hd := goeHermiteMicroscopicScale_pos hn
  have hds := goeHermiteMicroscopicScale_mul_sqrt_le hn
  refine (integral_two_pow_coordinateCount_gueOscillatorDensity_le n measurableSet_Icc).trans ?_
  apply Real.exp_le_exp.mpr
  refine (trace_hermiteRestrictionGram_Icc_le n (mul_nonneg hd.le hR) hc).trans ?_
  change 2 * (d * R) * (16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n) ≤ _
  have h := mul_le_mul_of_nonneg_left hds (show 0 ≤ 32 * R * hermiteFunction 0 0 ^ 2 by positivity)
  convert h using 1
  ring

end LevyProbe
