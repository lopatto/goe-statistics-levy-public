module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Converting a weighted energy crossing estimate into the finite-speed entry tail. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the exponentially large weight on a distant
entry turns a uniform stopped energy bound into a uniform tail for that entry. -/
theorem measure_shortRange_entry_crossing_le_of_weightedEnergy {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (G : ℝ → Set Ω) (w f : ℝ → ι → Ω → ℝ) (i : ι) {T D B δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ s j ω, 0 ≤ w s j ω)
    (hFar : ∀ s ∈ Icc 0 T, ∀ ω ∈ G s, Real.exp B ≤ w s i ω)
    (hMax : P {ω | (∀ s ∈ Icc 0 T, ω ∈ G s) ∧
        ∃ s ∈ Icc 0 T, Real.exp B * δ^2 < ∑ j, w s j ω*(f s j ω)^2} ≤
      ENNReal.ofReal (D/(Real.exp B*δ^2))) :
    P {ω | (∀ s ∈ Icc 0 T, ω ∈ G s) ∧ ∃ s ∈ Icc 0 T, δ < |f s i ω|} ≤
      ENNReal.ofReal (D/(Real.exp B*δ^2)) := by
  classical
  refine (measure_mono ?_).trans hMax
  rintro ω ⟨hG,s,hs,hLarge⟩
  refine ⟨hG,s,hs,?_⟩
  have hSq : δ^2 < (f s i ω)^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hLarge hδ.le (by decide : 2 ≠ 0)
  calc
    _ < Real.exp B * (f s i ω)^2 := mul_lt_mul_of_pos_left hSq (Real.exp_pos B)
    _ ≤ w s i ω * (f s i ω)^2 :=
      mul_le_mul_of_nonneg_right (hFar s hs ω (hG s hs)) (sq_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun j => w s j ω*(f s j ω)^2)
      (fun j _ => mul_nonneg (hw s j ω) (sq_nonneg _))
      (Finset.mem_univ i)

/-- The exponential finite-speed tail dominates every prescribed power of the
matrix dimension, including powers used for union bounds over labels and start times. -/
theorem eventually_shortRange_exp_neg_rpow_le_nat_rpow {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c*(n:ℝ)^ε) ≤ (n:ℝ)^(-D) := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let a := c/(|D|+1)
  have ha : 0 < a := div_pos hc (by positivity)
  have hSmall := hCast.eventually ((isLittleO_log_rpow_atTop hε).bound ha)
  filter_upwards [hSmall,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hn₀' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn₀'
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn₀'
  have hp : 0 ≤ (n:ℝ)^ε := Real.rpow_nonneg hn₀.le _
  change ‖Real.log (n:ℝ)‖ ≤ a * ‖(n:ℝ)^ε‖ at hn
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hp] at hn
  have hc' : (|D|+1)*a = c := mul_div_cancel₀ _ (by positivity)
  have hBound : D*Real.log (n:ℝ) ≤ c*(n:ℝ)^ε := calc
    _ ≤ (|D|+1)*Real.log (n:ℝ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)) hl
    _ ≤ (|D|+1)*(a*(n:ℝ)^ε) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by rw [← mul_assoc,hc']
  rw [Real.rpow_def_of_pos hn₀ (-D),Real.exp_le_exp]
  convert neg_le_neg hBound using 1 <;> ring

end LevyProbe
