module

public import Gaussian.ShortRangeComparisonUniformTail
public import Gaussian.ShortRangeFiniteSpeedTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit overwhelming probability for the two-time comparison remainder. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace LevyProbe

/-- The fixed-start Gaussian bound has a common exponent when its
threshold is proportional to the square root of its bracket budget. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_uniform_exp_le_from_sections
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    {scale C : ℝ} (hScale : 0 < scale) (hC : 0 < C)
    (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ)
    {s₀ s₁ b η : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (h₀₁ : s₀ ≤ 2*s₁) (hb : s₁ ≤ b) (hη : 0 ≤ η)
    {n : ℕ} (hn : 0 < n) (hMesh : (b-s₁)/(n:ℝ) ≤ s₀)
    (good : Set Ω) (hDrift : ∀ ω ∈ good, ContinuousOn (fun t => drift t ω) (Icc s₁ b))
    (hSections : ∀ q ∈ Icc s₁ b,
      P (good ∩ {ω | ∃ v ∈ Icc q b, η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q) <
        |shortRangeComparisonEnergyRemainder scale q diff drift ω v|}) ≤
      2*ENNReal.ofReal (Real.exp (-(η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q))^2 /
        (16*((8*scale^2*C^4)*shortRangeBracketBudget s₀ s₁ q))))) :
    P (good ∩ {ω | ∃ u ∈ Icc s₁ b, ∃ v ∈ Icc u b,
        (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u diff drift ω v|}) ≤
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-η^2/(128*scale^2*C^4)))) := by
  obtain ⟨grid,hCard,hGrid,hCover⟩ := exists_shortRange_uniform_left_time_grid hb hn
  have hFail (q : ℝ) (hq : q ∈ grid) := hSections q (hGrid hq)
  have hExp (q : ℝ) (hq : q ∈ grid) :
      -(η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q))^2 /
        (16*((8*scale^2*C^4)*shortRangeBracketBudget s₀ s₁ q)) = -η^2/(128*scale^2*C^4) := by
    have hV := shortRangeBracketBudget_pos h₀ h₁ (hGrid hq).1
    rw [mul_pow,Real.sq_sqrt hV.le]
    field_simp [hScale.ne',hC.ne',hV.ne']
    ring
  have hBase := measure_good_shortRangeComparisonEnergyRemainder_uniform_le_of_grid P scale diff drift h₀ h₁
    h₀₁ hη good hDrift grid hGrid (fun u hu => by
      obtain ⟨q,hq,hqu,hDist⟩ := hCover u hu
      exact ⟨q,hq,hqu,hDist.trans hMesh⟩) (fail := 2*ENNReal.ofReal (Real.exp (-η^2/(128*scale^2*C^4))))
    (fun q hq => by simpa only [hExp q hq] using hFail q hq)
  exact hBase.trans (mul_le_mul_left (by exact_mod_cast hCard) _)

/-- A left start grid of cardinality at most `n+1` preserves
all polynomial failure bounds at a threshold proportional to `n^ε`. -/
theorem eventually_shortRangeComparisonEnergy_gaussian_union_le_nat_rpow {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(n:ℝ)^(2*ε)/2))) ≤ ENNReal.ofReal ((n:ℝ)^(-D)) := by
  have hExp := eventually_shortRange_exp_neg_rpow_le_nat_rpow (c := (1:ℝ)/2)
    (ε := 2*ε) (by norm_num) (by positivity) (D+3)
  filter_upwards [hExp,eventually_ge_atTop (2:ℕ)] with n hTail hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn']
  have hPoly : (((n+1):ℕ):ℝ)*2 ≤ (n:ℝ)^3 := by
    have hSq : (2:ℝ)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hn' 2
    have hMul := mul_le_mul_of_nonneg_right hSq hn₀.le
    push_cast
    nlinarith only [hMul,hn']
  have hAlg : (n:ℝ)^3*(n:ℝ)^(-(D+3)) = (n:ℝ)^(-D) := by
    rw [← Real.rpow_natCast (n:ℝ) 3,← Real.rpow_add hn₀]
    congr 1
    push_cast
    ring
  have hTail' : Real.exp (-(n:ℝ)^(2*ε)/2) ≤ (n:ℝ)^(-(D+3)) := by
    rw [show -(n:ℝ)^(2*ε)/2 = -((1:ℝ)/2)*(n:ℝ)^(2*ε) by ring]
    exact hTail
  calc
    _ = ENNReal.ofReal ((((n+1):ℕ):ℝ)*2*Real.exp (-(n:ℝ)^(2*ε)/2)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (((n+1):ℕ):ℝ)),ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat,mul_assoc]
    _ ≤ ENNReal.ofReal ((n:ℝ)^3*(n:ℝ)^(-(D+3))) := ENNReal.ofReal_le_ofReal
      (mul_le_mul hPoly hTail' (Real.exp_pos _).le (by positivity))
    _ = _ := congrArg ENNReal.ofReal hAlg

end LevyProbe
