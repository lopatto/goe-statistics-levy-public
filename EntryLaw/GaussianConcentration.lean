module

public import EntryLaw.RemovalLaplace
import TauCeti.Probability.Moments.HansonWright
import Mathlib.Analysis.MeanInequalities

/-! Concentration of the Gaussian squared norm for the lower resolvent bounds. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace LevyProbe

private theorem l2_opNorm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Finset.sum_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x.ofLp

private theorem sum_sq_toEuclideanCLM_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    (∑ i, (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) x) i ^ 2) = x ⬝ᵥ A *ᵥ x := by
  rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, IsSelfAdjoint.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hA.nonneg, Matrix.inner_toEuclideanCLM]
  exact (CFC.sqrt_nonneg A).isSelfAdjoint.map _

private theorem integral_sq_standard_gaussian :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable)] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

/-- Transport the two-sided Hanson–Wright bound to the squared norm of
a Gaussian with positive semidefinite covariance. -/
theorem measureReal_gaussian_sumSquares_deviation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian 0 A).real {y | t < |(∑ i, y i ^ 2) - A.trace|} ≤
      2 * Real.exp (-(1 / 3200) *
        min (t^2 / (∑ i, ∑ j, A i j ^ 2)) (t / ‖A‖)) := by
  let γ := gaussianReal 0 1
  let P := Measure.pi (fun _ : ι => γ)
  let X (i : ι) (x : ι → ℝ) := x i
  have hIndep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hLaw (i : ι) : HasLaw (X i) γ P := by
    have h : MeasurePreserving (X i) P γ := measurePreserving_eval _ i
    exact ⟨h.measurable.aemeasurable, h.map_eq⟩
  have hSub (i : ι) : HasSubgaussianMGF (X i) 1 P := (hLaw i).hasSubgaussianMGF
  have hCenter : (∫ x : ι → ℝ, x ⬝ᵥ A *ᵥ x ∂P) = A.trace := by
    have h := (hIndep.integral_dotProduct_mulVec_eq_sum_diag hSub A).2
    change (∫ x : ι → ℝ, x ⬝ᵥ A *ᵥ x ∂P) = ∑ i, A i i * ∫ x, (x i)^2 ∂P at h
    rw [h, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (∫ x : ι → ℝ, (x i)^2 ∂P) = 1 := by
      calc
        _ = ∫ y : ℝ, y^2 ∂P.map (X i) :=
          (integral_map (hLaw i).aemeasurable (by fun_prop)).symm
        _ = _ := by rw [(hLaw i).map_eq]; exact integral_sq_standard_gaussian
    rw [hi, mul_one, Matrix.diag_apply]
  have hB := hIndep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hSub A ht
  change P.real {x | t < |x ⬝ᵥ A *ᵥ x - ∫ z : ι → ℝ, z ⬝ᵥ A *ᵥ z ∂P|} ≤ _ at hB
  rw [hCenter] at hB
  norm_num only [NNReal.coe_one, one_pow, one_mul] at hB
  let f (x : ι → ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) (toLp 2 x)
  have hf : Measurable f := by unfold f; fun_prop
  have hMap : P.map f = multivariateGaussian 0 A := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x j
    simp [f]
  rw [← hMap, map_measureReal_apply hf (measurableSet_lt measurable_const (by fun_prop))]
  apply le_trans (le_of_eq ?_) hB
  congr 1
  ext x
  change t < |(∑ i, f x i ^ 2) - A.trace| ↔ t < |x ⬝ᵥ A *ᵥ x - A.trace|
  exact iff_of_eq (congrArg (fun s : ℝ => t < |s - A.trace|)
    (sum_sq_toEuclideanCLM_sqrt hA (toLp 2 x)))


/-- `sumlower`: the covariance-square bound at the stated numerical threshold. -/
theorem measureReal_gaussian_sumSquares_log_deviation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    (multivariateGaussian 0 A).real
      {y | 50 * ℓ^10 * Real.sqrt (∑ i, ∑ j, A i j ^ 2) < |(∑ i, y i ^ 2) - A.trace|} ≤
        Real.exp (-ℓ^2) := by
  by_cases hZero : A = 0
  · subst A
    have hDirac : multivariateGaussian (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ) =
        Measure.dirac 0 := by simp [multivariateGaussian]
    rw [hDirac, Measure.real, Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop))]
    simp [(Real.exp_pos _).le]
  let F := Real.sqrt (∑ i, ∑ j, A i j ^ 2)
  let b := 50 * ℓ^10
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hℓ2 : 1 ≤ ℓ^2 := by nlinarith
  have hb : 6400 * ℓ^2 ≤ b := by
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hℓ (8 : ℕ)
    change 6400 * ℓ^2 ≤ 50 * ℓ^10
    rw [show ℓ^10 = ℓ^8 * ℓ^2 by rw [← pow_add]]
    nlinarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg ℓ)]
  have hb₀ : 0 ≤ b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hFs : F^2 = ∑ i, ∑ j, A i j^2 := Real.sq_sqrt (by positivity)
  have hOp : 0 < ‖A‖ := norm_pos_iff.mpr hZero
  have hNorm : ‖A‖ ≤ F := l2_opNorm_le_sqrt_sum_sq A
  have hF : 0 < F := hOp.trans_le hNorm
  have hMin : b ≤ min ((b*F)^2 / (∑ i, ∑ j, A i j^2)) (b*F / ‖A‖) := by
    apply le_min
    · rw [← hFs, mul_pow, mul_div_cancel_right₀ _ (pow_pos hF _).ne']
      nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hb₁)]
    · exact (le_div_iff₀ hOp).mpr (mul_le_mul_of_nonneg_left hNorm hb₀)
  have hTail := measureReal_gaussian_sumSquares_deviation_le hA (mul_nonneg hb₀ hF.le)
  refine hTail.trans ?_
  have hExponent : -(1 / 3200) * min
      ((b*F)^2 / (∑ i, ∑ j, A i j^2)) (b*F / ‖A‖) ≤ -(ℓ^2 + ℓ^2) := by
    linarith
  have hExp : 2 * Real.exp (-ℓ^2) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (ℓ^2)])
  calc
    _ ≤ 2 * Real.exp (-(ℓ^2 + ℓ^2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by norm_num)
    _ = (2 * Real.exp (-ℓ^2)) * Real.exp (-ℓ^2) := by rw [neg_add, Real.exp_add, mul_assoc]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le


/-- The high absolute moment is bounded on the simultaneous Gaussian-coordinate
event, for any nonnegative power and without independence of the coordinates. -/
theorem measureReal_gaussian_absPower_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) :
    (multivariateGaussian 0 A).real
      {w | ℓ^a * (∑ j, (A j j)^(a/2)) < ∑ j, |w j|^a} ≤
        2 * (Fintype.card ι : ℝ) * Real.exp (-ℓ^2 / 2) := by
  refine (measureReal_mono (s₂ := {w : EuclideanSpace ℝ ι | ∃ j, ℓ * Real.sqrt (A j j) < |w j|})
    ?_).trans (measureReal_gaussian_badCoordinates_le hA hℓ)
  intro w hw
  change ∃ j, ℓ * Real.sqrt (A j j) < |w j|
  by_contra hn
  push Not at hn
  have hSum : (∑ j : ι, |w j|^a) ≤ ℓ^a * ∑ j, (A j j)^(a/2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      |w j|^a ≤ (ℓ * Real.sqrt (A j j))^a := Real.rpow_le_rpow (abs_nonneg _) (hn j) ha
      _ = _ := by
        rw [Real.mul_rpow hℓ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hA.diag_nonneg, show (1/2 : ℝ) * a = a/2 by ring]
  exact (not_lt_of_ge hSum) hw

/-- `wjpwja`: normalized finite-dimensional interpolation at the conjugate
exponents in the lower fractional moment estimate. -/
theorem normalized_sq_le_abs_power_interp {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    {r a : ℝ} (hr₂ : r < 2) (ha₂ : 2 < a) :
    let p := (a-r) / (a-2)
    let q := (a-r) / (2-r)
    (∑ j, (w j)^2) / (n : ℝ) ≤
      ((∑ j, |w j|^r) / (n : ℝ))^(1/p) * ((∑ j, |w j|^a) / (n : ℝ))^(1/q) := by
  let p := (a-r) / (a-2)
  let q := (a-r) / (2-r)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have har : 0 < a-r := by linarith
  have hp : 0 < p := div_pos har (sub_pos.mpr ha₂)
  have hq : 0 < q := div_pos har (sub_pos.mpr hr₂)
  have hpInv : 1/p = (a-2)/(a-r) := by dsimp only [p]; rw [one_div_div]
  have hqInv : 1/q = (2-r)/(a-r) := by dsimp only [q]; rw [one_div_div]
  have hpqSum : 1/p + 1/q = 1 := by
    rw [hpInv, hqInv, ← add_div]
    exact (div_eq_one_iff_eq har.ne').mpr (by ring)
  have hpq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_div (sub_pos.mpr ha₂)).mpr (by linarith), ?_⟩
    simpa only [one_div] using hpqSum
  have hpqWeighted : r/p + a/q = 2 := by
    rw [← mul_one_div r p, ← mul_one_div a q, hpInv, hqInv]
    field_simp [har.ne']
    ring
  have hF := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun j : Fin n => |w j|^(r/p)) (g := fun j => |w j|^(a/q)) hpq
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hPair (x : ℝ) : |x|^(r/p) * |x|^(a/q) = x^2 := by
    by_cases hx : x = 0
    · subst x
      -- If one exponent vanishes or is negative, the other exponent is positive.
      have hpos : 0 < a/q := div_pos (by linarith) hq
      rw [abs_zero, Real.zero_rpow hpos.ne', mul_zero, zero_pow (by decide)]
    · rw [← Real.rpow_add (abs_pos.mpr hx), hpqWeighted, Real.rpow_two, sq_abs]
  have hR (x : ℝ) : (|x|^(r/p))^p = |x|^r := by
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hp.ne']
  have hA (x : ℝ) : (|x|^(a/q))^q = |x|^a := by
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hq.ne']
  simp_rw [hPair, hR, hA] at hF
  change (∑ j, (w j)^2) / (n : ℝ) ≤
      ((∑ j, |w j|^r) / (n : ℝ))^(1/p) * ((∑ j, |w j|^a) / (n : ℝ))^(1/q)
  rw [Real.div_rpow (by positivity) hn'.le, Real.div_rpow (by positivity) hn'.le,
    div_mul_div_comm, ← Real.rpow_add hn', hpqSum, Real.rpow_one]
  exact div_le_div_of_nonneg_right hF hn'.le


/-- `lowersum1`: lower fractional moment for a centered Gaussian vector.
The covariance hypotheses and interpolation exponents coincide with the manuscript. -/
theorem measureReal_gaussian_small_absPower_le {r a : ℝ} (hr : r ∈ Ioo 0 2) (ha : a ∈ Ioc 2 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → 2 ≤ Real.log n →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef →
      let U := (∑ i, ∑ j, A i j^2) / (n : ℝ)^2
      let V := A.trace / (n : ℝ)
      let X := (∑ j, (A j j)^(a/2)) / (n : ℝ)
      let p := (a-r) / (a-2)
      let q := (a-r) / (2-r)
      100 * (Real.log n)^10 * Real.sqrt U < V →
      (multivariateGaussian 0 A).real
        {w | (∑ j, |w j|^r) / (n : ℝ) ≤ V^p / (C * (X * (Real.log n)^8)^(p/q))} ≤
        C * Real.exp (-(Real.log n)^2 / 2) := by
  let p := (a-r) / (a-2)
  let q := (a-r) / (2-r)
  let C₀ := (2 : ℝ)^p * (16 : ℝ)^(p/q)
  let C := max 3 C₀
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn hlog A hA
  let L := Real.log n
  let U := (∑ i, ∑ j, A i j^2) / (n : ℝ)^2
  let V := A.trace / (n : ℝ)
  let X₀ := ∑ j, (A j j)^(a/2)
  let X := X₀ / (n : ℝ)
  let F := Real.sqrt (∑ i, ∑ j, A i j^2)
  let B := X * L^8
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
  let H : Set (EuclideanSpace ℝ (Fin n)) := {w | 16 * L^8 * X₀ < ∑ j, |w j|^a}
  let S : Set (EuclideanSpace ℝ (Fin n)) := {w | 50 * L^10 * F < |(∑ i, w i^2) - A.trace|}
  change 100 * L^10 * Real.sqrt U < V →
    μ.real {w | (∑ j, |w j|^r) / (n : ℝ) ≤ V^p / (C * B^(p/q))} ≤ C * Real.exp (-L^2 / 2)
  intro hUV
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : 2 ≤ L := hlog
  have hLpos : 0 < L := by linarith
  have har : 0 < a-r := by linarith [ha.1, hr.2]
  have hp : 0 < p := div_pos har (sub_pos.mpr ha.1)
  have hq : 0 < q := div_pos har (sub_pos.mpr hr.2)
  have ha₀ : 0 ≤ a := by linarith [ha.1]
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hV : 0 < V := (by positivity : 0 ≤ 100 * L^10 * Real.sqrt U).trans_lt hUV
  have hUsqrt : Real.sqrt U = F / (n : ℝ) := by
    dsimp only [U, F]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hn']
  have hUV' : 100 * L^10 * F < A.trace := by
    apply (div_lt_div_iff_of_pos_right hn').mp
    simpa only [hUsqrt, V, mul_div_assoc] using hUV
  have hTrace : 0 < A.trace := (by positivity : 0 ≤ 100 * L^10 * F).trans_lt hUV'
  obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 < A i i := by
    by_contra h
    push Not at h
    have hSum : A.trace ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hX₀ : 0 < X₀ :=
    (Real.rpow_pos_of_pos hi (a/2)).trans_le
      (Finset.single_le_sum (f := fun j => (A j j)^(a/2))
        (fun _ _ => Real.rpow_nonneg hA.diag_nonneg _) (Finset.mem_univ _))
  have hB : 0 < B := mul_pos (div_pos hX₀ hn') (pow_pos hLpos _)
  have hHTail : μ.real H ≤ 2 * (n : ℝ) * Real.exp (-2 * L^4) := by
    let ℓ := 2 * L^2
    have hℓ : 0 ≤ ℓ := by positivity
    have hℓ' : 1 ≤ ℓ := by dsimp only [ℓ]; nlinarith
    have hPow : ℓ^a ≤ 16 * L^8 := by
      calc
        _ ≤ ℓ^(4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ' ha.2
        _ = _ := by rw [Real.rpow_ofNat]; dsimp only [ℓ]; ring
    have hSubset : H ⊆ {w | ℓ^a * X₀ < ∑ j, |w j|^a} := by
      intro w hw
      exact (mul_le_mul_of_nonneg_right hPow hX₀.le).trans_lt hw
    refine (measureReal_mono hSubset).trans ?_
    have h := measureReal_gaussian_absPower_tail_le hA ha₀ hℓ
    rw [Fintype.card_fin] at h
    refine h.trans_eq ?_
    congr 2
    dsimp only [ℓ]
    ring
  have hSTail : μ.real S ≤ Real.exp (-L^2) := measureReal_gaussian_sumSquares_log_deviation_le hA hL
  have hEvent : {w : EuclideanSpace ℝ (Fin n) |
      (∑ j, |w j|^r) / (n : ℝ) ≤ V^p / (C * B^(p/q))} ⊆ H ∪ S := by
    intro w hw
    by_contra hBad
    have hHi : (∑ j, |w j|^a) ≤ 16 * L^8 * X₀ := not_lt.mp (fun h => hBad (Or.inl h))
    have hSq : |(∑ i, w i^2) - A.trace| ≤ 50 * L^10 * F :=
      not_lt.mp (fun h => hBad (Or.inr h))
    have hLo : V/2 < (∑ j, w j^2) / (n : ℝ) := by
      have hLowerSum : A.trace / 2 < ∑ j, w j^2 := by linarith [(abs_le.mp hSq).1]
      calc
        V/2 = (A.trace/2)/(n : ℝ) := by dsimp only [V]; ring
        _ < _ := div_lt_div_of_pos_right hLowerSum hn'
    let R := (∑ j, |w j|^r) / (n : ℝ)
    let T := (∑ j, |w j|^a) / (n : ℝ)
    have hR : 0 ≤ R := by positivity
    have hT : 0 ≤ T := by positivity
    have hTHi : T ≤ 16 * B := by
      calc
        _ ≤ (16 * L^8 * X₀) / (n : ℝ) := div_le_div_of_nonneg_right hHi hn'.le
        _ = _ := by dsimp only [B, X]; ring
    have hHolder : (∑ j, w j^2) / (n : ℝ) ≤ R^(1/p) * T^(1/q) :=
      normalized_sq_le_abs_power_interp hn w.ofLp hr.2 ha.1
    have hInterp : V/2 < R^(1/p) * (16*B)^(1/q) :=
      hLo.trans_le (hHolder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT hTHi (one_div_pos.mpr hq).le) (Real.rpow_nonneg hR _)))
    have hRaised := Real.rpow_lt_rpow (by positivity : 0 ≤ V/2) hInterp hp
    rw [Real.mul_rpow (Real.rpow_nonneg hR _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hR, one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity : 0 ≤ 16*B), show 1/q*p = p/q by ring] at hRaised
    have hLower : V^p / (C₀ * B^(p/q)) < R := by
      calc
        _ = (V/2)^p / (16*B)^(p/q) := by
          dsimp only [C₀]
          rw [Real.div_rpow hV.le (by norm_num), Real.mul_rpow (by norm_num) hB.le]
          ring
        _ < _ := (div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr hRaised
    have hCompare : V^p / (C * B^(p/q)) ≤ V^p / (C₀ * B^(p/q)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hV.le _)
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos hB _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB.le _))
    exact (not_le_of_gt (hCompare.trans_lt hLower)) hw
  have hL4 : L^2 ≤ L^4 := by
    have hLL : 1 ≤ L^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hLL)]
  have hLg : (n : ℝ) * Real.exp (-2 * L^4) ≤ Real.exp (-L^2 / 2) := by
    rw [show (n : ℝ) = Real.exp L from (Real.exp_log hn').symm, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ μ.real (H ∪ S) := measureReal_mono hEvent
    _ ≤ μ.real H + μ.real S := measureReal_union_le _ _
    _ ≤ 2 * (n : ℝ) * Real.exp (-2 * L^4) + Real.exp (-L^2) := add_le_add hHTail hSTail
    _ ≤ 3 * Real.exp (-L^2 / 2) := by
      rw [mul_assoc]
      have hExp : Real.exp (-L^2) ≤ Real.exp (-L^2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end LevyProbe
