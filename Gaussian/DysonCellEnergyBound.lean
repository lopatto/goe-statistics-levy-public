module

public import Gaussian.DysonOUGenerator
public import Gaussian.DysonLogObservable

/-! The reciprocal-gap drift has a deterministic quadratic bound relative to any ordered base. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The quadratic energy of a strict Dyson configuration relative to an
ordered vector grows at a rate of at most the number of particles. -/
theorem sum_two_sub_mul_dysonRepulsion_le {n : ℕ} (hn : 0 < n)
    {x d : Fin n → ℝ} (hx : StrictMono x) (hd : Monotone d) :
    (∑ i, 2*(x i-d i)*dysonRepulsion x i) ≤ (n : ℝ) := by
  let u := fun i : Fin n => x i-d i
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTerm (i j : Fin n) : (u i-u j)/(x i-x j) ≤ 1 := by
    by_cases he : i = j
    · subst j
      simp
    have hNe : x i-x j ≠ 0 := sub_ne_zero.mpr fun hij => he (hx.injective hij)
    have hEq : (u i-u j)/(x i-x j) = 1-(d i-d j)/(x i-x j) := by
      unfold u
      field_simp [hNe]
      ring
    rw [hEq]
    apply sub_le_self
    rcases le_total i j with hij | hji
    · have hPos := div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (hd hij)))
        (neg_nonneg.mpr (sub_nonpos.mpr (hx.monotone hij)))
      simpa only [neg_div,div_neg,neg_neg] using hPos
    · exact div_nonneg (sub_nonneg.mpr (hd hji)) (sub_nonneg.mpr (hx.monotone hji))
  have hPair := half_sum_dysonLog_gap_direction x u
  have hRewrite : (∑ i, 2*u i*dysonRepulsion x i) =
      (2/(n : ℝ))*∑ i, ((∑ j ∈ Finset.univ.erase i, (x i-x j)⁻¹)*u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold dysonRepulsion
    ring
  change (∑ i, 2*u i*dysonRepulsion x i) ≤ _
  rw [hRewrite,← hPair]
  have hBound : (∑ i, ∑ j, (u i-u j)/(x i-x j)) ≤ (n : ℝ)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))
      _ = _ := by simp [pow_two]
  have hComp := mul_le_mul_of_nonneg_left hBound (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hN.le)
  calc
    _ = (1/(n : ℝ))*∑ i, ∑ j, (u i-u j)/(x i-x j) := by ring
    _ ≤ (1/(n : ℝ))*(n : ℝ)^2 := hComp
    _ = _ := by field_simp [hN.ne']

end LevyProbe
