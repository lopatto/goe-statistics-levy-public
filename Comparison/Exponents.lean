module

public import Reduction.Ensembles
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The quantitative exponent choices in the single-site comparison. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- `omegadefinition`: the uniform exponent for the comparison event. -/
def comparisonEpsilon {α : ℝ} (p : Cutoffs α) : ℝ :=
  α / 100 * min ((4-α)*p.ν-1) (min ((2-α)*p.ν-α*p.ρ)
    (min (p.ν-p.ρ) (min (p.ρ/2) 1)))

/-- `omegadefinition`: the summable power in the comparison estimate. -/
def comparisonRate {α : ℝ} (p : Cutoffs α) : ℝ :=
  let ε := comparisonEpsilon p
  min ((α-2*ε)*p.ρ-20*ε) (min ((2-α)*p.ν-α*p.ρ-20*ε)
    (min ((4-α)*p.ν-1-20*ε) ((4-2*α)*p.ν-20*ε)))

/-- `omegadefinition`: each comparison margin is strict under the original cutoff
inequalities, and the explicit choices leave the stated room for derivatives. -/
theorem comparisonExponents_bounds {α : ℝ} (ha : 0 < α) (ha₂ : α < 2) (p : Cutoffs α) :
    let a := (2-α)*p.ν
    let r₁ := (4-α)*p.ν-1
    let r₂ := a-α*p.ρ
    let ε := comparisonEpsilon p
    let ω := comparisonRate p
    0 < a ∧ a < 1/2 ∧ 0 < ε ∧ ε < ω ∧ 2*ε < p.ρ ∧
      ω+16*ε ≤ min r₁ (min r₂ (2*a))-4*ε ∧
      min r₁ (min r₂ (2*a))-4*ε < 1 ∧ ω+8*ε < r₂ ∧ r₂ < a := by
  intro a r₁ r₂ ε ω
  have hν : 0 < p.ν := p.ρ_pos.trans p.ρ_lt_ν
  have hρ : 0 < p.ρ := p.ρ_pos
  have hρhalf : p.ρ < 1/2 := p.ρ_lt_ν.trans p.ν_lt_half
  have hα₄ : 0 < 4-α := by linarith only [ha₂]
  have hα₂' : 0 < 4-2*α := by linarith only [ha₂]
  have ha₀ : 0 < a := mul_pos (sub_pos.mpr ha₂) hν
  have ha₁ : a < 1/2 := by
    have h := (lt_div_iff₀ hα₂').1 p.ν_upper
    dsimp [a]
    nlinarith only [h]
  have hr₁ : 0 < r₁ := by
    have h := (div_lt_iff₀ hα₄).1 p.ν_lower
    dsimp [r₁]
    nlinarith only [h]
  have hr₂ : 0 < r₂ := sub_pos.mpr p.ρ_gap
  have hr₂a : r₂ < a := by dsimp only [r₂]; exact sub_lt_self _ (mul_pos ha hρ)
  let c := min r₁ (min r₂ (min (p.ν-p.ρ) (min (p.ρ/2) 1)))
  have hc : 0 < c := lt_min hr₁ (lt_min hr₂
    (lt_min (sub_pos.mpr p.ρ_lt_ν) (lt_min (half_pos hρ) zero_lt_one)))
  have hε : 0 < ε := mul_pos (by positivity : 0 < α/100) hc
  have hε₁ : 100*ε ≤ α*r₁ := by
    change 100*(α/100*c) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (show c ≤ r₁ from min_le_left _ _) ha.le]
  have hε₂ : 100*ε ≤ α*r₂ := by
    change 100*(α/100*c) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (show c ≤ r₂ from (min_le_right _ _).trans (min_le_left _ _)) ha.le]
  have hερ : 200*ε ≤ α*p.ρ := by
    change 200*(α/100*c) ≤ _
    have hle : c ≤ p.ρ/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [mul_le_mul_of_nonneg_left hle ha.le]
  have hεr₁ : 50*ε < r₁ := by
    nlinarith only [hε₁, mul_lt_mul_of_pos_right ha₂ hr₁]
  have hεr₂ : 50*ε < r₂ := by
    nlinarith only [hε₂, mul_lt_mul_of_pos_right ha₂ hr₂]
  have hω : ε < ω := by
    change ε < min ((α-2*ε)*p.ρ-20*ε) (min (r₂-20*ε) (min (r₁-20*ε) ((4-2*α)*p.ν-20*ε)))
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
    · nlinarith only [hερ, hε, mul_lt_mul_of_pos_left hρhalf hε]
    · linarith only [hε, hεr₂]
    · linarith only [hε, hεr₁]
    · dsimp only [a] at hr₂a
      nlinarith only [hεr₂, hε, hr₂a, ha₀]
  have hερ' : 2*ε < p.ρ := by nlinarith only [hερ, hε, mul_lt_mul_of_pos_right ha₂ hρ]
  have hw₂ : ω ≤ r₂-20*ε := by
    unfold ω comparisonRate
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hw₁ : ω ≤ r₁-20*ε := by
    unfold ω comparisonRate
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwₐ : ω ≤ 2*a-20*ε := by
    have h :=
      (min_le_right ((α-2*ε)*p.ρ-20*ε)
        (min (r₂-20*ε) (min (r₁-20*ε) ((4-2*α)*p.ν-20*ε)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    change ω ≤ (4-2*α)*p.ν-20*ε at h
    dsimp only [a]
    nlinarith only [h]
  have hwshift : ω+16*ε ≤ min r₁ (min r₂ (2*a))-4*ε := by
    rw [le_sub_iff_add_le, le_min_iff, le_min_iff]
    exact ⟨by linarith only [hw₁], by linarith only [hw₂], by linarith only [hwₐ]⟩
  have hmin : min r₁ (min r₂ (2*a)) ≤ 2*a := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ha₀, ha₁, hε, hω, hερ', hwshift, by linarith only [hmin, ha₁, hε],
    by linarith only [hw₂, hε], hr₂a⟩

/-- `c0d`: one integer Taylor order works for all sizes and admissible test
orders above the resulting fixed lower bound. -/
theorem exists_comparisonTaylorOrder {α : ℝ} (ha : 0 < α) (ha₂ : α < 2)
    (p : Cutoffs α) (C₀ : ℝ) :
    ∃ θ : ℕ, 0 < θ ∧ C₀ * comparisonEpsilon p + 3 <
      (θ : ℝ) * (p.ρ-2*comparisonEpsilon p) := by
  have hsmall := (comparisonExponents_bounds ha ha₂ p).2.2.2.2.1
  have hgap : 0 < p.ρ-2*comparisonEpsilon p := sub_pos.mpr hsmall
  obtain ⟨θ, hθ⟩ := exists_nat_gt ((C₀ * comparisonEpsilon p + 3) / (p.ρ-2*comparisonEpsilon p))
  refine ⟨θ+1, by omega, (div_lt_iff₀ hgap).1 (hθ.trans ?_)⟩
  exact_mod_cast (show θ < θ+1 by omega)

/-- `terms4estimate`, `terms2estimate`: the four normalized rate
exponents required after summing over the sites all retain the same decay. -/
theorem comparison_error_powers {α N : ℝ} (ha : 0 < α) (ha₂ : α < 2)
    (p : Cutoffs α) (hN : 1 ≤ N) :
    let ε := comparisonEpsilon p
    let ω := comparisonRate p
    let a := (2-α)*p.ν
    N^(8*ε+1-(4-α)*p.ν) ≤ N^(-ω) ∧
      N^(8*ε-2*a) ≤ N^(-ω) ∧
      N^(8*ε-a-(2-α)*p.ρ) ≤ N^(-ω) ∧
      N^(5*ε+α*p.ρ-a) ≤ N^(-ω) := by
  intro ε ω a
  obtain ⟨_, _, hε, _, _, hmargin, _, h₂, _⟩ := comparisonExponents_bounds ha ha₂ p
  have h₁ : ω + 16*ε ≤ ((4-α)*p.ν-1) - 4*ε :=
    hmargin.trans (sub_le_sub_right (min_le_left _ _) _)
  have hₐ : ω + 16*ε ≤ 2*a - 4*ε :=
    hmargin.trans (sub_le_sub_right ((min_le_right _ _).trans (min_le_right _ _)) _)
  have hρ : 0 < (2-α)*p.ρ := mul_pos (sub_pos.mpr ha₂) p.ρ_pos
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN ?_,
    Real.rpow_le_rpow_of_exponent_le hN ?_,
    Real.rpow_le_rpow_of_exponent_le hN ?_,
    Real.rpow_le_rpow_of_exponent_le hN ?_⟩
  · linarith only [hε,h₁]
  · linarith only [hε,hₐ]
  · linarith only [h₂,hρ,mul_pos ha p.ρ_pos]
  · linarith only [hε,h₂]

end LevyProbe
