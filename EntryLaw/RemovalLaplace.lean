module

public import EntryLaw.RemovalCharacteristic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian decoupling for positive semidefinite forms with independent removal entries. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix WithLp Complex
open scoped RealInnerProductSpace NNReal MatrixOrder Matrix.Norms.L2Operator

namespace LevyProbe

private theorem integral_exp_mul_dotProduct_pi {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ι → ℝ) :
    (∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ u : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : ι => μ)) = ∏ j, charFun μ (u j) := by
  simp_rw [dotProduct, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    integral_fintype_prod_eq_prod (f := fun j x => Complex.exp (((x * u j : ℝ) : ℂ) * Complex.I)),
    charFun_apply_real, Complex.ofReal_mul, mul_comm _ ((u _ : ℝ) : ℂ)]

private theorem integral_exp_mul_dotProduct_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (t : ℝ) (x : ι → ℝ) :
    (∫ w : EuclideanSpace ℝ ι, Complex.exp (((x ⬝ᵥ (fun i => t * w i) : ℝ) : ℂ) * Complex.I)
      ∂multivariateGaussian 0 A) =
      (Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2) : ℂ) := by
  let v : EuclideanSpace ℝ ι := toLp 2 (t • x)
  have hinner (w : EuclideanSpace ℝ ι) : x ⬝ᵥ (fun i => t * w i) = ⟪w, v⟫ := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      v, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hinner, ← charFun_apply, charFun_multivariateGaussian hA, inner_zero_right,
    ofReal_zero, zero_mul, zero_sub]
  have hq : v ⬝ᵥ (A *ᵥ v) = t^2 * (x ⬝ᵥ (A *ᵥ x)) := by
    change (t • x) ⬝ᵥ (A *ᵥ (t • x)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hq]
  push_cast
  rw [neg_div]

/-- Gaussian characteristic-function decoupling with the exact covariance, before
the product bound and the Gaussian-coordinate truncation. -/
theorem integral_quadratic_exp_eq_gaussian_charProduct {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (t : ℝ) :
    (↑(∫ x : ι → ℝ, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2)
      ∂Measure.pi (fun _ : ι => μ)) : ℂ) =
      ∫ w : EuclideanSpace ℝ ι, ∏ j, charFun μ (t * w j) ∂multivariateGaussian 0 A := by
  let ν := Measure.pi (fun _ : ι => μ)
  let g := multivariateGaussian (0 : EuclideanSpace ℝ ι) A
  let f (z : (ι → ℝ) × EuclideanSpace ℝ ι) :=
    Complex.exp (((z.1 ⬝ᵥ (fun i => t * z.2 i) : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f (ν.prod g) := (integrable_const (1 : ℝ)).mono'
    (by unfold f dotProduct; fun_prop)
    (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  change (↑(∫ x, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2) ∂ν) : ℂ) =
    ∫ w, ∏ j, charFun μ (t * w j) ∂g
  rw [← integral_complex_ofReal]
  simp_rw [← integral_exp_mul_dotProduct_multivariateGaussian hA]
  change (∫ x, ∫ w, f (x,w) ∂g ∂ν) = _
  rw [← integral_prod _ hf, integral_prod_symm _ hf]
  apply integral_congr_ae
  exact ae_of_all _ fun w => integral_exp_mul_dotProduct_pi μ (fun j => t * w j)


theorem gaussianReal_abs_tail_le (v : ℝ≥0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (gaussianReal 0 v).real {x | ℓ * Real.sqrt v < |x|} ≤
      2 * Real.exp (-ℓ^2 / 2) := by
  by_cases hv : v = 0
  · subst v
    have h0 : 0 ∉ {x : ℝ | ℓ * Real.sqrt (0 : ℝ) < |x|} := by simp
    have hm : MeasurableSet {x : ℝ | ℓ * Real.sqrt (0 : ℝ) < |x|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [gaussianReal_zero_var]
    change (Measure.dirac (0 : ℝ)).real {x : ℝ | ℓ * Real.sqrt (0 : ℝ) < |x|} ≤ _
    rw [Measure.real, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h0]
    positivity
  let u := ℓ * Real.sqrt (v : ℝ)
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hu : 0 ≤ u := mul_nonneg hℓ (Real.sqrt_nonneg _)
  have hSub : HasSubgaussianMGF id v (gaussianReal 0 v) :=
    ⟨integrable_exp_mul_gaussianReal, fun t => by rw [mgf_id_gaussianReal]; simp⟩
  have hRight : (gaussianReal 0 v).real {x | u < x} ≤ Real.exp (-ℓ^2 / 2) := by
    refine (measureReal_mono (s₁ := {x : ℝ | u < x}) (s₂ := {x : ℝ | u ≤ x})
      (fun x hx => (show u < x from hx).le)).trans ?_
    have h := hSub.measure_ge_le hu
    have hnorm : u^2 / (2 * (v : ℝ)) = ℓ^2 / 2 := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt hv'.le]
      field_simp [hv'.ne']
    rw [neg_div, hnorm, ← neg_div] at h
    exact h
  have hLeft : (gaussianReal 0 v).real {x | u < -x} ≤ Real.exp (-ℓ^2 / 2) := by
    have heq : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    have hmap := map_measureReal_apply (μ := gaussianReal 0 v) measurable_neg
      (s := {x : ℝ | u < x}) (measurableSet_lt measurable_const measurable_id)
    rw [heq] at hmap
    exact hmap.symm.trans_le hRight
  have heq : {x : ℝ | u < |x|} = {x | u < x} ∪ {x | u < -x} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, abs_eq_max_neg, lt_max_iff]
  change (gaussianReal 0 v).real {x | u < |x|} ≤ _
  rw [heq]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- All Gaussian coordinates obey their simultaneous variance-normalized bound
except with the stated probability. Zero-variance coordinates are included. -/
theorem measureReal_gaussian_badCoordinates_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (multivariateGaussian 0 A).real
      {w | ∃ j, ℓ * Real.sqrt (A j j) < |w j|} ≤
        2 * (Fintype.card ι : ℝ) * Real.exp (-ℓ^2 / 2) := by
  let f (j : ι) : Set (EuclideanSpace ℝ ι) := {w | ℓ * Real.sqrt (A j j) < |w j|}
  have heq : {w : EuclideanSpace ℝ ι | ∃ j, ℓ * Real.sqrt (A j j) < |w j|} = ⋃ j, f j := by
    ext w
    simp [f]
  rw [heq]
  refine (measureReal_iUnion_fintype_le f).trans ?_
  have hmeas (j : ι) : MeasurableSet {x : ℝ | ℓ * Real.sqrt (A j j) < |x|} :=
    measurableSet_lt measurable_const (by fun_prop)
  calc
    _ ≤ ∑ _j : ι, 2 * Real.exp (-ℓ^2 / 2) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hA (i := j)
      rw [show f j = (fun w : EuclideanSpace ℝ ι => w j) ⁻¹'
        {x : ℝ | ℓ * Real.sqrt (A j j) < |x|} from rfl,
        ← map_measureReal_apply hp.measurable (hmeas j), hp.map_eq]
      simpa only [PiLp.zero_apply, Real.coe_toNNReal _ hA.diag_nonneg] using
        gaussianReal_abs_tail_le (A j j).toNNReal hℓ
    _ = _ := by simp; ring


/-- Comparison for an independent-entry quadratic form when the scalar
characteristic function has a negative power and a positive quadratic bound. -/
theorem integral_quadratic_exp_le_of_charFun_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {α a b ℓ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ)
    (hbound : ∀ u : ℝ, ‖charFun μ u‖ ≤ Real.exp (-a * |u|^α + b * u^2)) (t : ℝ) :
    (∫ x : ι → ℝ, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2) ∂Measure.pi (fun _ : ι => μ)) ≤
      (∫ w : EuclideanSpace ℝ ι, Real.exp (-a * |t|^α * ∑ j, |w j|^α)
        ∂multivariateGaussian 0 A) *
      Real.exp (b * t^2 * ℓ^2 * A.trace) + 2 * (Fintype.card ι : ℝ) * Real.exp (-ℓ^2 / 2) := by
  let g := multivariateGaussian (0 : EuclideanSpace ℝ ι) A
  let f (w : EuclideanSpace ℝ ι) := ∏ j, charFun μ (t * w j)
  let h (w : EuclideanSpace ℝ ι) := Real.exp (-a * |t|^α * ∑ j, |w j|^α)
  let d := Real.exp (b * t^2 * ℓ^2 * A.trace)
  let G : Set (EuclideanSpace ℝ ι) := {w | ∀ j, |w j| ≤ ℓ * Real.sqrt (A j j)}
  have hG : MeasurableSet G := by
    have hEq : G = ⋂ j : ι, {w : EuclideanSpace ℝ ι | |w j| ≤ ℓ * Real.sqrt (A j j)} := by
      ext w
      simp [G]
    rw [hEq]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hfOne (w : EuclideanSpace ℝ ι) : ‖f w‖ ≤ 1 := by
    change ‖∏ j, charFun μ (t * w j)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_charFun_le_one _)
  have hfm : Measurable f := by
    exact Finset.measurable_prod _ fun j _ => measurable_charFun.comp (by fun_prop)
  have hfi : Integrable f g :=
    (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable (ae_of_all _ hfOne)
  have hhi : Integrable h g := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold h
      fun_prop
    · exact ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have hs : 0 ≤ ∑ j : ι, |w j|^α := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ha) (Real.rpow_nonneg (abs_nonneg _) _)) hs
  have hGood (w : EuclideanSpace ℝ ι) (hw : w ∈ G) : ‖f w‖ ≤ d * h w := by
    have hSq : (∑ j : ι, (w j)^2) ≤ ℓ^2 * A.trace := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : |w j| ≤ ℓ * Real.sqrt (A j j) := hw j
      have hs := pow_le_pow_left₀ (abs_nonneg (w j)) hj (2 : ℕ)
      rwa [sq_abs, mul_pow, Real.sq_sqrt hA.diag_nonneg] at hs
    calc
      ‖f w‖ = ∏ j, ‖charFun μ (t * w j)‖ := norm_prod _ _
      _ ≤ ∏ j, Real.exp (-a * |t * w j|^α + b * (t * w j)^2) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hbound _)
      _ = Real.exp (-a * |t|^α * (∑ j, |w j|^α) + b * t^2 * ∑ j, (w j)^2) := by
        rw [← Real.exp_sum]
        simp_rw [abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _), mul_pow,
          Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
      _ ≤ d * h w := by
        dsimp only [d, h]
        rw [← Real.exp_add, add_comm (b * t^2 * ℓ^2 * A.trace)]
        have hWeighted : b * t^2 * (∑ j : ι, (w j)^2) ≤ b * t^2 * ℓ^2 * A.trace := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSq (mul_nonneg hb (sq_nonneg t))
        exact Real.exp_le_exp.mpr (add_le_add (le_refl _) hWeighted)
  have hPos : 0 ≤ ∫ x : ι → ℝ, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2)
      ∂Measure.pi (fun _ : ι => μ) := integral_nonneg fun _ => (Real.exp_pos _).le
  change _ ≤ (∫ w, h w ∂g) * d + _
  calc
    _ = ‖∫ w, f w ∂g‖ := by
      rw [← integral_quadratic_exp_eq_gaussian_charProduct μ hA t, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hPos]
    _ ≤ ∫ w, ‖f w‖ ∂g := norm_integral_le_integral_norm _
    _ = (∫ w in G, ‖f w‖ ∂g) + ∫ w in Gᶜ, ‖f w‖ ∂g :=
      (integral_add_compl hG hfi.norm).symm
    _ ≤ (∫ w in G, d * h w ∂g) + ∫ _w in Gᶜ, (1 : ℝ) ∂g := by
      apply add_le_add
      · exact setIntegral_mono_on hfi.norm.integrableOn (hhi.const_mul d).integrableOn hG hGood
      · exact setIntegral_mono_on hfi.norm.integrableOn (integrable_const _) hG.compl (fun w _ => hfOne w)
    _ ≤ (∫ w, h w ∂g) * d + 2 * (Fintype.card ι : ℝ) * Real.exp (-ℓ^2 / 2) := by
      rw [integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, mul_comm d]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (setIntegral_le_integral hhi (ae_of_all _ fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
      · have heq : Gᶜ = {w | ∃ j, ℓ * Real.sqrt (A j j) < |w j|} := by
          ext w
          simp [G, not_forall, not_le]
        rw [heq]
        exact measureReal_gaussian_badCoordinates_le hA hℓ


/-- `quadraticlaw2`: the manuscript's bound for independent scaled removals.
The Gaussian integral uses the actual positive semidefinite square root. -/
theorem integral_removed_quadratic_exp_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N n : ℕ), 0 < N → n ≤ N →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → ∀ t : ℝ,
      (∫ x : Fin n → ℝ, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x))) / 2)
        ∂Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ) ^ (-p.ν))))) ≤
      (∫ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-c * |t|^α / (N : ℝ) *
          ∑ j, |(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y) j|^α)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
      Real.exp (C * t^2 * (N : ℝ) ^ (-1 - p.ν * (2 - α)) * (Real.log N)^2 * A.trace) +
        2 * (N : ℝ) * Real.exp (-(Real.log N)^2 / 2) := by
  obtain ⟨c, C, hc, hC, hscalar⟩ := norm_charFun_scaledRemoval_le hα p law
  refine ⟨c, C, hc, hC, ?_⟩
  intro N n hN hn A hA t
  let μ := (scaledEntryLaw law N).map (middlePart ((N : ℝ) ^ (-p.ν)))
  have hmeas : Measurable (middlePart ((N : ℝ) ^ (-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  let a := c / (N : ℝ)
  let b := C * (N : ℝ) ^ (-1 - p.ν * (2 - α))
  let ℓ := Real.log N
  have ha : 0 ≤ a := div_nonneg hc.le (Nat.cast_nonneg N)
  have hb : 0 ≤ b := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hbound (u : ℝ) : ‖charFun μ u‖ ≤ Real.exp (-a * |u|^α + b * u^2) := by
    refine (hscalar N u hN).trans_eq (congrArg Real.exp ?_)
    dsimp only [a, b]
    ring
  refine (integral_quadratic_exp_le_of_charFun_bound μ hA ha hb hℓ hbound t).trans ?_
  have htransport :
      (∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-a * |t|^α * ∑ j, |w j|^α)
        ∂multivariateGaussian 0 A) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-c * |t|^α / (N : ℝ) *
          ∑ j, |(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y) j|^α)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have hMeas : Measurable (fun w : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-a * |t|^α * ∑ j, |w j|^α)) := by fun_prop
    rw [multivariateGaussian, integral_map (by fun_prop) hMeas.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [zero_add]
      congr 1
      dsimp only [a]
      ring
  rw [htransport, Fintype.card_fin]
  have hd : b * t^2 * ℓ^2 * A.trace =
      C * t^2 * (N : ℝ) ^ (-1 - p.ν * (2 - α)) * (Real.log N)^2 * A.trace := by
    dsimp only [b, ℓ]
    ring
  rw [hd]
  have hCast : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
  exact add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCast (by norm_num))
      (Real.exp_pos _).le)

end LevyProbe
