module

public import Comparison.CoordinateTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The comparison Taylor bounds at the manuscript's powers of the size. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- `l:jp`: the shifted partial inside the comparison box, with the original
fixed partial preserved and an explicit third-power remainder. -/
theorem norm_coordinateDerivative_near_le {m l θ d : ℕ} {F : (Fin m → ℝ) → ℝ}
    {N ε ρ C₀ K : ℝ} (hN : 1 ≤ N) (hε : 2*ε < ρ) (hK : 0 ≤ K)
    (horder : θ+1+l ≤ d) (hdecay : C₀*ε+3 < (θ : ℝ)*(ρ-2*ε))
    (hF : ContDiff ℝ d F) (a : Fin l → Fin m) (x x₀ : Fin m → ℝ)
    (hx : ∀ i, |x i| ≤ 2*N^ε) (hx₀ : ∀ i, |x₀ i| ≤ 2*N^ε)
    (hd : ‖x-x₀‖ ≤ K*N^(2*ε-ρ))
    (hFbound : ∀ q ≤ d, ∀ j : Fin q → Fin m, ∀ y : Fin m → ℝ,
      (∀ i, |y i| ≤ 2*N^ε) → |coordinateDerivative F j y| ≤ N^(C₀*ε)) :
    ‖coordinateDerivative F a x‖ ≤
      (max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), N^((2*ε-ρ)*j) *
        ∑ b : Fin j → Fin m, |coordinateDerivative F (Fin.append b a) x₀|) +
      ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(-3 : ℝ) := by
  let v := x-x₀
  let e := 2*ε-ρ
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hBox (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin m) :
      |(x₀+t • v) i| ≤ 2*N^ε := by
    have heq : (x₀+t • v) i = (1-t)*x₀ i + t*x i := by
      change x₀ i + t*(x i-x₀ i) = _
      ring
    rw [heq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    calc
      _ ≤ (1-t)*(2*N^ε) + t*(2*N^ε) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₀ i) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hx i) ht.1)
      _ = _ := by ring
  have hdF : ContDiff ℝ (θ+1+l : ℕ) F := hF.of_le (by exact_mod_cast horder)
  have hTaylor := norm_coordinateDerivative_taylor_remainder hdF a x₀ v
    (L := N^(C₀*ε)) (Real.rpow_nonneg hN₀.le _)
    (fun t ht j => hFbound _ horder (Fin.append j a) (x₀+t • v) (hBox t ht))
  have hval : x₀+v = x := by dsimp [v]; abel
  rw [hval] at hTaylor
  let poly := ∑ j ∈ Finset.range (θ+1), (j.factorial : ℝ)⁻¹ *
    ∑ b : Fin j → Fin m, (∏ i, v (b i)) * coordinateDerivative F (Fin.append b a) x₀
  have hpow (j : ℕ) : ‖v‖^j ≤ K^j * N^(e*j) := by
    calc
      _ ≤ (K*N^e)^j := pow_le_pow_left₀ (norm_nonneg _) hd _
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (N^e), ← Real.rpow_mul hN₀.le]
  have hcoef (j : ℕ) (hj : j ≤ θ) : ‖v‖^j ≤ (max 1 K)^θ*N^(e*j) := by
    have hk : K^j ≤ (max 1 K)^θ :=
      (pow_le_pow_left₀ hK (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hj)
    exact (hpow j).trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hN₀.le _))
  have hPoly : ‖poly‖ ≤ (max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), N^(e*j) *
        ∑ b : Fin j → Fin m, |coordinateDerivative F (Fin.append b a) x₀|) := by
    unfold poly
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let W := ∑ b : Fin j → Fin m, |coordinateDerivative F (Fin.append b a) x₀|
    have hW : 0 ≤ W := Finset.sum_nonneg fun b _ => abs_nonneg _
    have hsum :
        ‖∑ b : Fin j → Fin m, (∏ i, v (b i)) * coordinateDerivative F (Fin.append b a) x₀‖ ≤
          ‖v‖^j*W := by
      refine (norm_sum_le _ _).trans ?_
      unfold W
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul, Real.norm_eq_abs (coordinateDerivative F (Fin.append b a) x₀), norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => norm_nonneg (v (b i)))
          (fun i _ => norm_le_pi_norm v (b i)))
    have hdiv : 0 ≤ (j.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hdiv₁ : (j.factorial : ℝ)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
    rw [norm_mul, Real.norm_of_nonneg hdiv]
    calc
      _ ≤ (j.factorial : ℝ)⁻¹ * (‖v‖^j*W) := mul_le_mul_of_nonneg_left hsum hdiv
      _ ≤ ‖v‖^j*W := mul_le_of_le_one_left (by positivity) hdiv₁
      _ ≤ ((max 1 K)^θ*N^(e*j))*W :=
        mul_le_mul_of_nonneg_right (hcoef j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hW
      _ = _ := mul_assoc _ _ _
  have hexp : C₀*ε+e*(θ+1) ≤ -3 := by
    dsimp only [e]
    push_cast
    nlinarith only [hε, hdecay]
  have htail :
      ((m : ℝ)^(θ+1)*N^(C₀*ε))*‖v‖^(θ+1)/(θ.factorial : ℝ) ≤
        ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(-3 : ℝ) := by
    calc
      _ ≤ ((m : ℝ)^(θ+1)*N^(C₀*ε))*(K^(θ+1)*N^(e*(θ+1)))/(θ.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa only [Nat.cast_add, Nat.cast_one] using hpow (θ+1))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hN₀.le _))) (Nat.cast_nonneg _)
      _ = ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(C₀*ε+e*(θ+1)) := by
        rw [Real.rpow_add hN₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity)
  have ht := norm_add_le (coordinateDerivative F a x - poly) poly
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add (hTaylor.trans htail) hPoly).trans_eq (add_comm _ _))

end LevyProbe
