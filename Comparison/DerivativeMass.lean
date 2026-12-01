module

public import Comparison.TaylorScales
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A finite sum of the coordinate derivatives controlled by the conditional test bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `gvcompare`: sum the absolute coordinate derivatives, with their
ordered multiplicities, through the specified order. -/
def testDerivativeSum {m : ℕ} (F : (Fin m → ℝ) → ℝ) (d : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (d+1), ∑ j : Fin l → Fin m, |coordinateDerivative F j x|

/-- `gvcompare`: the derivative sum is nonnegative. -/
theorem testDerivativeSum_nonneg {m : ℕ} (F : (Fin m → ℝ) → ℝ) (d : ℕ) (x : Fin m → ℝ) :
    0 ≤ testDerivativeSum F d x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `gvcompare`: a coordinate derivative is bounded by the same finite sum. -/
theorem abs_coordinateDerivative_le_testDerivativeSum {m l d : ℕ}
    (F : (Fin m → ℝ) → ℝ) (j : Fin l → Fin m) (x : Fin m → ℝ) (hl : l ≤ d) :
    |coordinateDerivative F j x| ≤ testDerivativeSum F d x := by
  classical
  refine (Finset.single_le_sum (s := Finset.univ) (a := j)
    (f := fun b => |coordinateDerivative F b x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)).trans ?_
  unfold testDerivativeSum
  exact Finset.single_le_sum (s := Finset.range (d+1)) (a := l)
    (f := fun k => ∑ b : Fin k → Fin m, |coordinateDerivative F b x|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

/-- `gvcompare`: the manuscript's uniform conditional bound controls the
integral of the finite derivative sum with its exact dimension factor. -/
theorem integral_testDerivativeSum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m d : ℕ} (F : (Fin m → ℝ) → ℝ) (X : Ω → Fin m → ℝ) {J : ℝ}
    (hint : ∀ l ≤ d, ∀ j : Fin l → Fin m,
      Integrable (fun ω => |coordinateDerivative F j (X ω)|) μ)
    (hJ : ∀ l ≤ d, ∀ j : Fin l → Fin m,
      (∫ ω, |coordinateDerivative F j (X ω)| ∂μ) ≤ J) :
    (∫ ω, testDerivativeSum F d (X ω) ∂μ) ≤
      (∑ l ∈ Finset.range (d+1), (m : ℝ)^l) * J := by
  classical
  unfold testDerivativeSum
  rw [integral_finsetSum (Finset.range (d+1))
    (f := fun l ω => ∑ j : Fin l → Fin m, |coordinateDerivative F j (X ω)|)
    (fun l hl => integrable_finsetSum Finset.univ
      (f := fun j : Fin l → Fin m => fun ω => |coordinateDerivative F j (X ω)|)
      (fun j _ => hint l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) j))]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hd := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [integral_finsetSum Finset.univ
    (f := fun j : Fin l → Fin m => fun ω => |coordinateDerivative F j (X ω)|)
    (fun j _ => hint l hd j)]
  calc
    _ ≤ ∑ _j : Fin l → Fin m, J := Finset.sum_le_sum fun j _ => hJ l hd j
    _ = _ := by
      simp [Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]

/-- A nearby test partial is controlled by a finite mass at the original
coordinate vector and the Taylor error. The constants depend only on the
coordinate count, the Taylor order and the displacement cap. -/
theorem abs_coordinateDerivative_near_le_testDerivativeSum
    {m l θ d : ℕ} {F : (Fin m → ℝ) → ℝ} {N ε ρ C₀ K : ℝ}
    (hN : 1 ≤ N) (hε : 2*ε < ρ) (hK : 0 ≤ K)
    (horder : θ+1+l ≤ d) (hdecay : C₀*ε+3 < (θ : ℝ)*(ρ-2*ε))
    (hF : ContDiff ℝ d F) (a : Fin l → Fin m) (x x₀ : Fin m → ℝ)
    (hx : ∀ i, |x i| ≤ 2*N^ε) (hx₀ : ∀ i, |x₀ i| ≤ 2*N^ε)
    (hd : ‖x-x₀‖ ≤ K*N^(2*ε-ρ))
    (hFbound : ∀ q ≤ d, ∀ j : Fin q → Fin m, ∀ y : Fin m → ℝ,
      (∀ i, |y i| ≤ 2*N^ε) → |coordinateDerivative F j y| ≤ N^(C₀*ε)) :
    |coordinateDerivative F a x| ≤
      ((max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), (m : ℝ)^j)) *
        testDerivativeSum F (l+θ) x₀ +
      ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(-3 : ℝ) := by
  classical
  rw [← Real.norm_eq_abs]
  refine (norm_coordinateDerivative_near_le hN hε hK horder hdecay hF a x x₀
    hx hx₀ hd hFbound).trans ?_
  refine add_le_add ?_ le_rfl
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hθ : j ≤ θ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : N^((2*ε-ρ)*j) ≤ 1 := by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε.le) (Nat.cast_nonneg j))
  calc
    _ ≤ ∑ b : Fin j → Fin m, |coordinateDerivative F (Fin.append b a) x₀| :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hpow
    _ ≤ ∑ _b : Fin j → Fin m, testDerivativeSum F (l+θ) x₀ :=
      Finset.sum_le_sum fun b _ =>
        abs_coordinateDerivative_le_testDerivativeSum F (Fin.append b a) x₀ (by omega)
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]

/-- Increasing the highest order adds only nonnegative terms. -/
theorem testDerivativeSum_mono {m a b : ℕ} (hab : a ≤ b)
    (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    testDerivativeSum F a x ≤ testDerivativeSum F b x := by
  classical
  unfold testDerivativeSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab))
    (fun l _ _ => Finset.sum_nonneg fun j _ => abs_nonneg _)

/-- Every nearby derivative up to the indicated order uses the same
envelope at the original coordinate vector. -/
theorem norm_iteratedFDeriv_near_le_testDerivativeSum
    {m l q θ d : ℕ} {F : (Fin m → ℝ) → ℝ} {N ε ρ C₀ K : ℝ}
    (hN : 1 ≤ N) (hε : 2*ε < ρ) (hK : 0 ≤ K)
    (hlq : l ≤ q) (horder : θ+1+q ≤ d) (hdecay : C₀*ε+3 < (θ : ℝ)*(ρ-2*ε))
    (hF : ContDiff ℝ d F) (x x₀ : Fin m → ℝ)
    (hx : ∀ i, |x i| ≤ 2*N^ε) (hx₀ : ∀ i, |x₀ i| ≤ 2*N^ε)
    (hd : ‖x-x₀‖ ≤ K*N^(2*ε-ρ))
    (hFbound : ∀ r ≤ d, ∀ j : Fin r → Fin m, ∀ y : Fin m → ℝ,
      (∀ i, |y i| ≤ 2*N^ε) → |coordinateDerivative F j y| ≤ N^(C₀*ε)) :
    ‖iteratedFDeriv ℝ l F x‖ ≤
      (max 1 (m : ℝ))^q *
        (((max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), (m : ℝ)^j)) *
          testDerivativeSum F (q+θ) x₀ +
        ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(-3 : ℝ)) := by
  let A := (max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), (m : ℝ)^j)
  let R := ((m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ))*N^(-3 : ℝ)
  let L := A*testDerivativeSum F (q+θ) x₀+R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    have hN₀ : 0 ≤ N := (by norm_num : (0 : ℝ) ≤ 1).trans hN
    positivity
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hA (testDerivativeSum_nonneg ..)) hR
  have hpartial (a : Fin l → Fin m) : |coordinateDerivative F a x| ≤ L := by
    refine (abs_coordinateDerivative_near_le_testDerivativeSum hN hε hK
      (by omega) hdecay hF a x x₀ hx hx₀ hd hFbound).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (testDerivativeSum_mono (show l+θ ≤ q+θ by omega) F x₀) hA) le_rfl
  calc
    _ ≤ (m : ℝ)^l * L := norm_iteratedFDeriv_le_coordinateDerivative F x hL hpartial
    _ ≤ (max 1 (m : ℝ))^q * L := by
      apply mul_le_mul_of_nonneg_right _ hL
      exact (pow_le_pow_left₀ (Nat.cast_nonneg m) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hlq)

/-- A uniform bound on the test partials gives a mass bound with
the exact count of the ordered derivatives. -/
theorem testDerivativeSum_le_of_uniform {m q : ℕ} (F : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) {L : ℝ}
    (h : ∀ l ≤ q, ∀ j : Fin l → Fin m, |coordinateDerivative F j x| ≤ L) :
    testDerivativeSum F q x ≤ (∑ l ∈ Finset.range (q+1), (m : ℝ)^l)*L := by
  classical
  unfold testDerivativeSum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  calc
    _ ≤ ∑ _j : Fin l → Fin m, L := Finset.sum_le_sum fun j _ =>
      h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) j
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]

/-- Transfer the entire test mass between nearby coordinates by spending
one more Taylor degree in each of its summands. -/
theorem testDerivativeSum_near_le (m q θ : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∀ {d : ℕ} {F : (Fin m → ℝ) → ℝ} (N ε ρ C₀ : ℝ),
      1 ≤ N → 2*ε < ρ → θ+1+q ≤ d → C₀*ε+3 < (θ : ℝ)*(ρ-2*ε) →
      ContDiff ℝ d F → ∀ x x₀ : Fin m → ℝ,
      (∀ a, |x a| ≤ 2*N^ε) → (∀ a, |x₀ a| ≤ 2*N^ε) → ‖x-x₀‖ ≤ K*N^(2*ε-ρ) →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*N^ε) → |coordinateDerivative F j y| ≤ N^(C₀*ε)) →
      testDerivativeSum F q x ≤ C*(testDerivativeSum F (q+θ) x₀+N^(-3 : ℝ)) := by
  let A := (max 1 K)^θ * (∑ j ∈ Finset.range (θ+1), (m : ℝ)^j)
  let R := (m : ℝ)^(θ+1)*K^(θ+1)/(θ.factorial : ℝ)
  let M := ∑ j ∈ Finset.range (q+1), (m : ℝ)^j
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(1+M)*(1+A+R), mul_pos (by linarith only [hM]) (by linarith only [hA,hR]), ?_⟩
  intro d F N ε ρ C₀ hN hε horder hdecay hF x x₀ hx hx₀ hdist hbox
  let T := testDerivativeSum F (q+θ) x₀
  let S := N^(-3 : ℝ)
  have hT : 0 ≤ T := testDerivativeSum_nonneg ..
  have hS : 0 ≤ S := Real.rpow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hN) _
  have hL : 0 ≤ A*T+R*S := by positivity
  have hb : ∀ l ≤ q, ∀ j : Fin l → Fin m, |coordinateDerivative F j x| ≤ A*T+R*S := by
    intro l hl j
    have horder' : θ+1+l ≤ d := by omega
    refine (abs_coordinateDerivative_near_le_testDerivativeSum hN hε hK horder'
      hdecay hF j x x₀ hx hx₀ hdist hbox).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (testDerivativeSum_mono (show l+θ ≤ q+θ by omega) F x₀) hA) le_rfl
  calc
    _ ≤ M*(A*T+R*S) := testDerivativeSum_le_of_uniform F x hb
    _ ≤ (1+M)*((1+A+R)*(T+S)) := by
      apply mul_le_mul _ _ hL (by positivity)
      · linarith
      · calc
          _ ≤ (1+A+R)*T+(1+A+R)*S := add_le_add
            (mul_le_mul_of_nonneg_right (by linarith only [hR]) hT)
            (mul_le_mul_of_nonneg_right (by linarith only [hA]) hS)
          _ = _ := by ring
    _ = _ := by ring

end LevyProbe
