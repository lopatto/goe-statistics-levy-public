module

public import Gaussian.ShortRangeEnergy
import Mathlib.Algebra.Order.Floor.Semiring

/-! Finite localized Nash inequalities for the short-range evolution in LSY v4, §4.2.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the absolute mass of a finite vector. -/
def shortRangeL1Mass (f : ι → ℝ) : ℝ := ∑ i, |f i|

/-- `universalityperturbation2`: the ordered-edge quadratic form in the finite
energy identity. -/
def shortRangeDirichletEnergy (rate : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, rate i j * (f j - f i)^2

theorem shortRangeDirichletEnergy_nonneg
    {rate : ι → ι → ℝ} (hRate : ∀ i j, 0 ≤ rate i j) (f : ι → ℝ) :
    0 ≤ shortRangeDirichletEnergy rate f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hRate i j) (sq_nonneg _)

/-- `universalityperturbation2`: a one-scale local Nash estimate. Each core
site has at least `m` neighbors whose rates dominate the inverse-square
scale. Pairs are counted with their ordering as in the energy identity. -/
theorem shortRange_nash_at_scale (rate : ι → ι → ℝ) (f : ι → ℝ)
    (core : Finset ι) (neighbors : ι → Finset ι) {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hSize : ∀ i ∈ core, m ≤ (neighbors i).card)
    (hEdge : ∀ i ∈ core, ∀ j ∈ neighbors i, i ≠ j → 1 ≤ C * (m : ℝ)^2 * rate i j) :
    (m : ℝ) * (∑ i ∈ core, (f i)^2) ≤
      C * (m : ℝ)^2 * shortRangeDirichletEnergy rate f + 2 * shortRangeL1Mass f ^ 2 := by
  have hPoint (i : ι) (hi : i ∈ core) : (m : ℝ) * (f i)^2 ≤
      ∑ j ∈ neighbors i, ((f j - f i)^2 + 2 * (|f i| * |f j|)) := by
    calc
      _ ≤ ((neighbors i).card : ℝ) * (f i)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSize i hi) (sq_nonneg _)
      _ = ∑ _j ∈ neighbors i, (f i)^2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have h := le_abs_self (f i * f j)
        rw [abs_mul] at h
        nlinarith [sq_nonneg (f j)]
  have hDiff : (∑ i ∈ core, ∑ j ∈ neighbors i, (f j - f i)^2) ≤
      C * (m : ℝ)^2 * shortRangeDirichletEnergy rate f := by
    calc
      _ ≤ ∑ i ∈ core, ∑ j ∈ neighbors i, C * (m : ℝ)^2 * (rate i j * (f j - f i)^2) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        by_cases h : i = j
        · simp [h]
        · rw [← mul_assoc]
          exact le_mul_of_one_le_left (sq_nonneg _) (hEdge i hi j hj h)
      _ ≤ ∑ i, ∑ j, C * (m : ℝ)^2 * (rate i j * (f j - f i)^2) := by
        have hNonneg (i j : ι) :
            0 ≤ C * (m : ℝ)^2 * (rate i j * (f j - f i)^2) :=
          mul_nonneg (mul_nonneg hC (sq_nonneg _)) (mul_nonneg (hRate i j) (sq_nonneg _))
        calc
          _ ≤ ∑ i ∈ core, ∑ j, C * (m : ℝ)^2 * (rate i j * (f j - f i)^2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun j _ _ => hNonneg i j)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => Finset.sum_nonneg fun j _ => hNonneg i j)
      _ = _ := by simp only [shortRangeDirichletEnergy, Finset.mul_sum]
  have hProduct : (∑ i ∈ core, ∑ j ∈ neighbors i, |f i| * |f j|) ≤ shortRangeL1Mass f ^ 2 := by
    calc
      _ ≤ ∑ i ∈ core, ∑ j, |f i| * |f j| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun j _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ∑ i, ∑ j, |f i| * |f j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by
        rw [shortRangeL1Mass, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
  calc
    _ = ∑ i ∈ core, (m : ℝ) * (f i)^2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ core, ∑ j ∈ neighbors i, ((f j - f i)^2 + 2 * (|f i| * |f j|)) :=
      Finset.sum_le_sum hPoint
    _ = (∑ i ∈ core, ∑ j ∈ neighbors i, (f j - f i)^2) +
        2 * ∑ i ∈ core, ∑ j ∈ neighbors i, |f i| * |f j| := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add hDiff (mul_le_mul_of_nonneg_left hProduct (by norm_num))

private theorem optimize_shortRange_nash {Z C E : ℝ} (hZ : 0 ≤ Z) (hZ₁ : Z ≤ 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hScale : ∀ m : ℕ, 1 ≤ m → m ≤ cutoff →
      (m : ℝ) * Z ≤ C * (m : ℝ)^2 * E + 2) :
    Z ^ 2 ≤ 10 * C * E + 4 * Z / (cutoff : ℝ) := by
  rcases hZ.eq_or_lt with hZero | hPos
  · rw [← hZero]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
    positivity
  let m := ⌈4 / Z⌉₊
  have hCeil : 4 / Z ≤ (m : ℝ) := Nat.le_ceil _
  have hOne : 1 ≤ m := by
    have hFour : (4 : ℝ) ≤ 4 / Z := (le_div_iff₀ hPos).mpr (by linarith)
    exact_mod_cast (by linarith only [hFour, hCeil] : (1 : ℝ) ≤ m)
  by_cases hm : m ≤ cutoff
  · have hLo : 4 ≤ (m : ℝ) * Z := (div_le_iff₀ hPos).mp hCeil
    have hHi : (m : ℝ) * Z ≤ 5 := by
      calc
        _ ≤ (4 / Z + 1) * Z :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / Z)).le hZ
        _ = 4 + Z := by field_simp
        _ ≤ _ := by linarith
    have hMain : (m : ℝ) * Z ≤ 2 * (C * (m : ℝ)^2 * E) := by
      linarith only [hLo, hScale m hOne hm]
    have hmPos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hOne)
    have hMain' : Z ≤ 2 * C * (m : ℝ) * E := by
      apply le_of_mul_le_mul_left _ hmPos
      convert hMain using 1; ring
    have hMul := mul_le_mul_of_nonneg_right hMain' hZ
    have hFinal := mul_le_mul_of_nonneg_left hHi (show 0 ≤ 2 * C * E by positivity)
    have hTail : 0 ≤ 4 * Z / (cutoff : ℝ) := by positivity
    nlinarith only [hMul, hFinal, hTail]
  · have hCut : (cutoff : ℝ) < 4 / Z := Nat.lt_ceil.mp (Nat.lt_of_not_ge hm)
    have hCut' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hPos).mp hCut).le hZ
    have hBound : Z ^ 2 ≤ 4 * Z / (cutoff : ℝ) := by
      apply (le_div_iff₀ (show 0 < (cutoff : ℝ) by exact_mod_cast hCutoff)).mpr
      nlinarith only [hCut']
    exact hBound.trans (le_add_of_nonneg_left (by positivity))

/-- `universalityperturbation2`: the cutoff Nash estimate for probability
mass data. The final term records the squared mass outside the core, where
edge lower bounds need not hold (LSY v4, (4.43)–(4.45)). -/
theorem shortRange_nash_truncated [DecidableEq ι] (rate : ι → ι → ℝ) (f : ι → ℝ)
    (core : Finset ι) (neighbors : ℕ → ι → Finset ι) {C : ℝ} (hC : 0 ≤ C)
    {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hRate : ∀ i j, 0 ≤ rate i j) (hMass : shortRangeL1Mass f ≤ 1)
    (hSize : ∀ m : ℕ, 1 ≤ m → m ≤ cutoff → ∀ i ∈ core, m ≤ (neighbors m i).card)
    (hEdge : ∀ m : ℕ, 1 ≤ m → m ≤ cutoff →
      ∀ i ∈ core, ∀ j ∈ neighbors m i, i ≠ j → 1 ≤ C * (m : ℝ)^2 * rate i j) :
    (∑ i, (f i)^2)^2 ≤
      20 * C * shortRangeDirichletEnergy rate f + 8 * (∑ i, (f i)^2) / (cutoff : ℝ) +
        2 * ∑ i ∈ Finset.univ \ core, (f i)^2 := by
  let Y := ∑ i, (f i)^2
  let Z := ∑ i ∈ core, (f i)^2
  let T := ∑ i ∈ Finset.univ \ core, (f i)^2
  let E := shortRangeDirichletEnergy rate f
  have hY : Y = T + Z := (Finset.sum_sdiff (Finset.subset_univ core)).symm
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => sq_nonneg (f i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg (f i)
  have hA : 0 ≤ shortRangeL1Mass f := Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  have hY₁ : Y ≤ 1 := by
    calc
      _ ≤ ∑ i, |f i| := by
        apply Finset.sum_le_sum
        intro i _
        have hAbs : |f i| ≤ 1 := (Finset.single_le_sum (f := fun j => |f j|)
          (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)).trans hMass
        rw [← sq_abs]
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hAbs (abs_nonneg (f i))
      _ ≤ _ := hMass
  have hZ₁ : Z ≤ 1 := by linarith only [hY, hY₁, hT]
  have hCut := optimize_shortRange_nash hZ hZ₁ hC
    (shortRangeDirichletEnergy_nonneg hRate f) hCutoff fun m hm hm' => by
      have hScale := shortRange_nash_at_scale rate f core (neighbors m) hC m hRate
        (hSize m hm hm') (hEdge m hm hm')
      have hMassSq : shortRangeL1Mass f ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hA hMass 2
      nlinarith only [hScale, hMassSq]
  change Z ^ 2 ≤ 10 * C * E + 4 * Z / (cutoff : ℝ) at hCut
  have hTail : T ^ 2 ≤ T := by
    have hT₁ : T ≤ 1 := by linarith only [hY, hY₁, hZ]
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hT₁ hT
  have hLinear : 4 * Z / (cutoff : ℝ) ≤ 4 * Y / (cutoff : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hY, hT]
  change Y ^ 2 ≤ 20 * C * E + 8 * Y / (cutoff : ℝ) + 2 * T
  have hSquare : Y ^ 2 ≤ 2 * Z ^ 2 + 2 * T ^ 2 := by rw [hY]; nlinarith [sq_nonneg (Z - T)]
  rw [show 8 * Y / (cutoff : ℝ) = 2 * (4 * Y / (cutoff : ℝ)) by ring]
  linarith only [hSquare, hCut, hLinear, hTail]

end LevyProbe
