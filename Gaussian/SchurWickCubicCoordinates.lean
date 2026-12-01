module

public import Gaussian.GOEQuadraticNoise
public import Comparison.GaussianParts
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact third Wick moment for weighted independent centered Gaussian squares. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

private theorem integrable_pow_stdGaussianReal (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  refine ((memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow').mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_pow]
  rfl

private theorem integrable_centeredSquare_pow_stdGaussianReal (k : ℕ) :
    Integrable (fun x : ℝ => (x^2-1)^k) (gaussianReal 0 1) := by
  have hI := ((integrable_pow_stdGaussianReal (2*k)).add (integrable_const (1 : ℝ))).const_mul ((2 : ℝ)^k)
  refine hI.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  change ‖(x^2-1)^k‖ ≤ (2:ℝ)^k*(x^(2*k)+1)
  rw [norm_pow,Real.norm_eq_abs,pow_mul]
  have hA : |x^2-1| ≤ x^2+1 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg x]
  by_cases hx : x^2 ≤ 1
  · have h := pow_le_pow_left₀ (abs_nonneg _) (hA.trans (show x^2+1 ≤ 2 by linarith)) k
    apply h.trans
    rw [mul_add,mul_one,add_comm]
    exact le_add_of_nonneg_right (by positivity)
  · have h := pow_le_pow_left₀ (abs_nonneg _) (hA.trans (show x^2+1 ≤ 2*x^2 by linarith)) k
    rw [mul_pow] at h
    apply h.trans
    rw [mul_add,mul_one]
    exact le_add_of_nonneg_right (by positivity)

/-- The third moment of a centered square of a real standard Gaussian is eight. -/
theorem integral_cube_centeredSquare_stdGaussian :
    (∫ x : ℝ, (x^2-1)^3 ∂gaussianReal 0 1) = 8 := by
  let μ := gaussianReal 0 1
  have h₂ : (∫ x : ℝ, x^2 ∂μ) = 1 := by
    simpa only [μ,NNReal.coe_one] using integral_sq_gaussianReal_zero_mean (v := 1)
  have h₄ : (∫ x : ℝ, x^4 ∂μ) = 3 := by
    simpa only [μ,sub_zero,NNReal.coe_one,one_pow,mul_one] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have h₆ : (∫ x : ℝ, x^6 ∂μ) = 15 := by
    have h := integral_mul_gaussianReal_eq_variance_mul_integral_derivative (v := 1)
      (by norm_num) (f := fun x => x^5) (f' := fun x => 5*x^4)
      (fun x => by simpa only [Nat.cast_ofNat,Nat.reduceSub] using hasDerivAt_pow 5 x)
      (integrable_pow_stdGaussianReal 5) ((integrable_pow_stdGaussianReal 4).const_mul 5)
      (by simpa only [← pow_succ',Nat.reduceAdd] using integrable_pow_stdGaussianReal 6)
    simp only [← pow_succ',Nat.reduceAdd,NNReal.coe_one,one_mul,integral_const_mul] at h
    rw [h₄] at h
    exact h.trans (by norm_num)
  have hEq (x : ℝ) : (x^2-1)^3 = x^6-3*x^4+3*x^2-1 := by ring
  simp_rw [hEq]
  change (∫ x : ℝ, x^6-3*x^4+3*x^2-1 ∂μ) = 8
  have h₆I := integrable_pow_stdGaussianReal 6
  have h₄I := (integrable_pow_stdGaussianReal 4).const_mul (3 : ℝ)
  have h₂I := (integrable_pow_stdGaussianReal 2).const_mul (3 : ℝ)
  rw [integral_sub (f := fun x : ℝ => x^6-3*x^4+3*x^2) (g := fun _ => (1 : ℝ))
      ((h₆I.sub h₄I).add h₂I) (integrable_const 1),
    integral_add (f := fun x : ℝ => x^6-3*x^4) (g := fun x => 3*x^2) (h₆I.sub h₄I) h₂I,
    integral_sub (f := fun x : ℝ => x^6) (g := fun x => 3*x^4) h₆I h₄I,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,h₂,h₄,h₆]
  norm_num

/-- Mixed cubic terms of independent centered Gaussian squares vanish.
This also permits complex weights, as in a resolvent coefficient. -/
theorem integral_cube_weightedCenteredSquare_gaussianPi
    {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℂ) :
    let μ := Measure.pi (fun _ : J => gaussianReal 0 1)
    let Q (w : J → ℝ) := ∑ j, c j*Complex.ofReal (w j^2-1)
    Integrable (fun w => (Q w)^3) μ ∧
      (∫ w, (Q w)^3 ∂μ) = 8*∑ j, (c j)^3 := by
  intro μ Q
  let ν := gaussianReal 0 1
  let Y (j : J) (x : ℝ) := c j*Complex.ofReal (x^2-1)
  have hInt (j : J) (k : ℕ) : Integrable (fun x => (Y j x)^k) ν := by
    refine ((integrable_centeredSquare_pow_stdGaussianReal k).ofReal.const_mul ((c j)^k)).congr
      (ae_of_all _ fun x => ?_)
    change (c j)^k*Complex.ofReal ((x^2-1)^k) = (Y j x)^k
    dsimp only [Y]
    rw [mul_pow,Complex.ofReal_pow]
  have hY (j : J) : (∫ x, Y j x ∂ν) = 0 := by
    dsimp only [Y,ν]
    rw [integral_const_mul,integral_complex_ofReal]
    have h := (centeredSquare_gaussianReal_moments (1:NNReal)).2.1
    simpa only [NNReal.coe_one,Complex.ofReal_zero,mul_zero] using congrArg (fun x : ℝ => c j*(x : ℂ)) h
  have hCube (j : J) : (∫ x, (Y j x)^3 ∂ν) = 8*(c j)^3 := by
    simp only [Y,ν,mul_pow,← Complex.ofReal_pow,integral_const_mul,integral_complex_ofReal,integral_cube_centeredSquare_stdGaussian]
    norm_num only [Complex.ofReal_ofNat]
    ring
  let U (i j k : J) (w : J → ℝ) := Y i (w i)*Y j (w j)*Y k (w k)
  let r (i j k q : J) : ℕ := (if i=q then 1 else 0)+(if j=q then 1 else 0)+(if k=q then 1 else 0)
  have hProd (i j k : J) (w : J → ℝ) : (∏ q, (Y q (w q))^(r i j k q)) = U i j k w := by
    simp only [r,U,pow_add,Finset.prod_mul_distrib]
    simp only [pow_ite,pow_one,pow_zero,Finset.prod_ite_eq,Finset.mem_univ,ite_true]
  have hUint (i j k : J) : Integrable (U i j k) μ := by
    have h := Integrable.fintype_prod (μ := fun _ : J => ν) (fun q => hInt q (r i j k q))
    simpa only [hProd] using h
  have hTerm (i j k : J) : (∫ w, U i j k w ∂μ) =
      if i=j ∧ i=k then 8*(c i)^3 else 0 := by
    by_cases h : i=j ∧ i=k
    · obtain ⟨rfl,rfl⟩ := h
      simp only [and_self,ite_true]
      let hE : MeasurePreserving (fun w : J → ℝ => w i) μ ν :=
        measurePreserving_eval (fun _ : J => ν) i
      have he (w : J → ℝ) : U i i i w = (Y i (w i))^3 := by simp only [U]; ring
      simp_rw [he]
      have hm : Measurable (fun x => (Y i x)^3) := by unfold Y; fun_prop
      rw [← integral_map (f := fun x => (Y i x)^3) hE.measurable.aemeasurable hm.aestronglyMeasurable,
        hE.map_eq,hCube]
    · rw [ite_eq_right h]
      have hS : ∃ q : J, r i j k q = 1 := by
        by_cases hij : i=j
        · subst j
          have hik : i ≠ k := fun hik => h ⟨rfl,hik⟩
          exact ⟨k,by simp [r,hik]⟩
        · by_cases hik : i=k
          · subst k
            exact ⟨j,by simp [r,hij]⟩
          · exact ⟨i,by simp [r,Ne.symm hij,Ne.symm hik]⟩
      obtain ⟨q,hq⟩ := hS
      simp_rw [← hProd i j k]
      rw [integral_fintype_prod_eq_prod (fun q x => (Y q x)^(r i j k q)) (μ := fun _ : J => ν)]
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simpa only [hq,pow_one] using hY q)
  have hSum (w : J → ℝ) : (Q w)^3 = ∑ i, ∑ j, ∑ k, U i j k w := by
    change (∑ j, Y j (w j))^3 = _
    rw [pow_succ,pow_two]
    simp only [Finset.sum_mul,Finset.mul_sum,U]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have hFam (i j : J) : Integrable (fun w => ∑ k, U i j k w) μ :=
    integrable_finsetSum _ (fun k _ => hUint i j k)
  have hFam' (i : J) : Integrable (fun w => ∑ j, ∑ k, U i j k w) μ :=
    integrable_finsetSum _ (fun j _ => hFam i j)
  simp_rw [hSum]
  refine ⟨integrable_finsetSum _ (fun i _ => hFam' i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hFam' i)]
  simp_rw [integral_finsetSum _ (fun j _ => hFam _ j),
    integral_finsetSum _ (fun k _ => hUint _ _ k),hTerm,ite_and]
  simp [Finset.mul_sum]

end LevyProbe
