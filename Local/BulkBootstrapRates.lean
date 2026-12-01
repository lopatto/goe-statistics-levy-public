module

public import EntryLaw.RemovalError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic exponent margins and vertical step bounds for the bulk bootstrap. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The margin denoted by `δ` in the bulk local-law proof. -/
def bulkBootstrapDelta {α : ℝ} (p : Cutoffs α) (q : ℝ) : ℝ :=
  min (removalComparisonExponent p.toRemovalCutoff) (min (p.ν - q) (min (q - (2-α)*p.ν) (1/2-q))) / 10

/-- The bulk local-law error exponent in the grid induction. -/
def bulkBootstrapKappa {α : ℝ} (p : Cutoffs α) (q : ℝ) : ℝ := bulkBootstrapDelta p q / 20

theorem bulkBootstrapKappa_bounds {α q : ℝ} (hα : α ∈ Ioo 1 2) (p : Cutoffs α)
    (haq : (2-α)*p.ν < q) (hqν : q < p.ν) :
    let κ := bulkBootstrapKappa p q
    0 < κ ∧ κ ≤ 1 ∧ κ < 1/2-q ∧ κ < α*(1-2*q)/8 ∧ κ < 2*removalComparisonExponent p.toRemovalCutoff := by
  let m := min (removalComparisonExponent p.toRemovalCutoff) (min (p.ν-q) (min (q-(2-α)*p.ν) (1/2-q)))
  have hθ := removalComparisonExponent_pos ⟨zero_lt_one.trans hα.1, hα.2⟩ p
  have hqhalf := hqν.trans p.ν_lt_half
  have hg : 0 < 1/2-q := sub_pos.mpr hqhalf
  have hq : 0 < q := (mul_pos (sub_pos.mpr hα.2) (p.ρ_pos.trans p.ρ_lt_ν)).trans haq
  have hm : 0 < m := lt_min hθ (lt_min (sub_pos.mpr hqν) (lt_min (sub_pos.mpr haq) hg))
  have hmθ : m ≤ removalComparisonExponent p.toRemovalCutoff := min_le_left _ _
  have hmg : m ≤ 1/2-q := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmul : 0 < (α-1)*(1/2-q) := mul_pos (sub_pos.mpr hα.1) hg
  change 0 < m/10/20 ∧ m/10/20 ≤ 1 ∧ m/10/20 < 1/2-q ∧
    m/10/20 < α*(1-2*q)/8 ∧ m/10/20 < 2*removalComparisonExponent p.toRemovalCutoff
  exact ⟨by linarith, by linarith, by linarith, by nlinarith only [hmg, hg, hmul], by linarith⟩

/-- The deterministic errors in an individual bulk bootstrap step vanish uniformly
for all sufficiently large dimensions. -/
theorem eventually_bulkBootstrapStep_bounds {α q κ a r s : ℝ} (hα : 0 < α)
    (hq : q < 1/2) (hκ : 0 < κ) (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧
      (N:ℝ)^(-κ) + 2*(N:ℝ)^(-5+2*q) + 2*(N:ℝ)^q*(N:ℝ)^(-20:ℝ) ≤ a ∧
      (N:ℝ)^(-κ) + 4*((N:ℝ)^(-5+2*q))^(α/2) ≤ r/2 ∧
      (N:ℝ)^(-5:ℝ) < s := by
  have htend {e : ℝ} (he : 0 < e) : Tendsto (fun N : ℕ => (N:ℝ)^(-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have htκ := htend hκ
  have hgap : 0 < 5-2*q := by linarith
  have htgap : Tendsto (fun N : ℕ => (N:ℝ)^(-5+2*q)) atTop (𝓝 0) := by
    rw [show -5+2*q = -(5-2*q) by ring]
    exact htend hgap
  have htbad : Tendsto (fun N : ℕ => (N:ℝ)^(-(20-q))) atTop (𝓝 0) := htend (by linarith)
  have htα : Tendsto (fun N : ℕ => (N:ℝ)^(-((5-2*q)*(α/2)))) atTop (𝓝 0) :=
    htend (mul_pos hgap (by positivity))
  have ht₁ : Tendsto
      (fun N : ℕ => (N:ℝ)^(-κ) + 2*(N:ℝ)^(-5+2*q) + 2*(N:ℝ)^(-(20-q))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (htκ.add (htgap.const_mul 2)).add (htbad.const_mul 2)
  have ht₂ : Tendsto
      (fun N : ℕ => (N:ℝ)^(-κ) + 4*(N:ℝ)^(-((5-2*q)*(α/2)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using htκ.add (htα.const_mul 4)
  filter_upwards [eventually_ge_atTop (2:ℕ), ht₁.eventually_lt_const ha,
    ht₂.eventually_lt_const (half_pos hr), (htend (by norm_num : (0:ℝ)<5)).eventually_lt_const hs]
    with N hN hfirst hsecond hlast
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hN, ?_, ?_, hlast⟩
  · rw [mul_assoc, ← Real.rpow_add hN₀, show q + (-20:ℝ) = -(20-q) by ring]
    exact hfirst.le
  · rw [← Real.rpow_mul hN₀.le, show (-5+2*q)*(α/2) = -((5-2*q)*(α/2)) by ring]
    exact hsecond.le

/-- Bounds on the resolvent and its change across one vertical mesh step. -/
theorem bulkBootstrap_height_bounds {N : ℕ} (hN : 0 < N) {q d η η₀ : ℝ}
    (hη : (N:ℝ)^(-q) ≤ η) (hη₀ : η ≤ η₀) (hd₀ : 0 ≤ d) (hd : d ≤ (N:ℝ)^(-5:ℝ)) :
    d/(η*η₀) ≤ (N:ℝ)^(-5+2*q) ∧ η⁻¹ ≤ (N:ℝ)^q := by
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hf : 0 < (N:ℝ)^(-q) := Real.rpow_pos_of_pos hN₀ _
  have hηpos := hf.trans_le hη
  have hprod : (N:ℝ)^(-q)*(N:ℝ)^(-q) ≤ η*η₀ :=
    mul_le_mul hη (hη.trans hη₀) hf.le hηpos.le
  constructor
  · calc
      d/(η*η₀) ≤ d/((N:ℝ)^(-q)*(N:ℝ)^(-q)) :=
        div_le_div_of_nonneg_left hd₀ (mul_pos hf hf) hprod
      _ ≤ (N:ℝ)^(-5:ℝ)/((N:ℝ)^(-q)*(N:ℝ)^(-q)) := div_le_div_of_nonneg_right hd (mul_pos hf hf).le
      _ = (N:ℝ)^(-5+2*q) := by
        rw [← Real.rpow_add hN₀, ← Real.rpow_sub hN₀]
        congr 1
        ring
  · calc
      η⁻¹ ≤ ((N:ℝ)^(-q))⁻¹ := inv_anti₀ hf hη
      _ = (N:ℝ)^q := by rw [Real.rpow_neg hN₀.le, inv_inv]

/-- The logarithm-squared error including its prefactor eventually lies below
any prescribed negative power. -/
theorem eventually_bulkBootstrap_logTail_lt {C : ℝ} (hC : 0 < C) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * Real.exp (-(Real.log N)^2/C) < (N:ℝ)^(-D) := by
  let b := max (Real.log C) 0 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : Real.log C < b := by
    dsimp [b]
    linarith [le_max_left (Real.log C) 0]
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (max 1 (C*(D+b))), eventually_ge_atTop (1:ℕ)]
    with N hL hN
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hL₁ : 1 ≤ Real.log N := (le_max_left _ _).trans hL
  have hL₂ : C*(D+b) ≤ Real.log N := (le_max_right _ _).trans hL
  have hL₃ : D+b ≤ Real.log N/C := (le_div_iff₀ hC).2 (by simpa [mul_comm] using hL₂)
  have hsquare := mul_le_mul_of_nonneg_right hL₃ (show 0 ≤ Real.log N by linarith)
  rw [div_mul_eq_mul_div, ← pow_two] at hsquare
  have hlinear : Real.log C < b * Real.log N := hbC.trans_le (le_mul_of_one_le_right hb.le hL₁)
  calc
    C * Real.exp (-(Real.log N)^2/C) =
        Real.exp (Real.log C) * Real.exp (-(Real.log N)^2/C) :=
      congrArg (fun x => x * Real.exp (-(Real.log N)^2/C)) (Real.exp_log hC).symm
    _ = Real.exp (Real.log C - (Real.log N)^2/C) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ < _ := by
      rw [Real.rpow_def_of_pos hN₀]
      exact Real.exp_lt_exp.mpr (by nlinarith only [hsquare,hlinear])

end LevyProbe
