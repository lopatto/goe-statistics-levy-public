module

public import EntryLaw.RemovalError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original height and rate choices for the near-zero local law. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- `localsmallalpha`: the near-zero corridor lies below the perturbation scale. -/
theorem exists_smallBootstrapDelta {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α) :
    ∃ δ > 0, δ < removalComparisonExponent p.toRemovalCutoff/2 ∧ δ < 1/2 ∧
      (2-α)*p.ν < 1/2-δ := by
  have h₂ : 0 < 4-2*α := by linarith [hα.2]
  have hν := (lt_div_iff₀ h₂).mp p.ν_upper
  have hg : 0 < 1/2-(2-α)*p.ν := by linarith only [hν]
  obtain ⟨δ,hδ,hlim⟩ := exists_between
    (lt_min (half_pos (removalComparisonExponent_pos hα p)) (lt_min (by norm_num : (0:ℝ) < 1/2) hg))
  exact ⟨δ,hδ,hlim.trans_le (min_le_left _ _),
    hlim.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    by linarith only [hlim.trans_le ((min_le_right _ _).trans (min_le_right _ _))]⟩

/-- `localsmallalpha`: the choice of s permits the quantitative cavity estimate
throughout the asserted rectangle, with the same rate for all three errors. -/
theorem smallBootstrap_errorBounds_atCutoff {α δ ε η : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (hδ : 0 < δ) (hδθ : δ < removalComparisonExponent p/2)
    (hδ₁ : δ < 1/2) (hε : ε ≤ δ/2) {n : ℕ} (hn : 0 < n)
    (hη : (n:ℝ)^(δ-1/2) ≤ η) :
    let s := α/2*(1-δ)
    let θ := removalComparisonExponent p
    0 < s ∧ s < α/2 ∧ 0 < η ∧ (n:ℝ)^(ε-s/α) ≤ η ∧
      (n*η^2)^(-α/8) + (n:ℝ)^(-θ) + (n:ℝ)^(-s/2)*η^(-α/2) ≤
        3*(n:ℝ)^(-α*δ/4) := by
  intro s θ
  have hα₀ := hα.1
  have hα₂ := hα.2
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hf : 0 < (n:ℝ)^(δ-1/2) := Real.rpow_pos_of_pos hN _
  have hη₀ := hf.trans_le hη
  have hs : 0 < s := mul_pos (half_pos hα₀) (by linarith)
  have hsβ : s < α/2 := mul_lt_of_lt_one_right (half_pos hα₀) (by linarith)
  have hExp : ε-s/α ≤ δ-1/2 := by
    have heq : s/α = (1-δ)/2 := by dsimp [s]; field_simp
    rw [heq]
    linarith
  refine ⟨hs,hsβ,hη₀,(Real.rpow_le_rpow_of_exponent_le hN₁ hExp).trans hη,?_⟩
  have hB : (n:ℝ)^(2*δ) ≤ (n:ℝ)*η^2 := by
    calc
      (n:ℝ)^(2*δ) = n*((n:ℝ)^(δ-1/2))^2 := by
        calc
          _ = (n:ℝ)^(1:ℝ) * (n:ℝ)^((δ-1/2)*2) := by
            rw [← Real.rpow_add hN]
            congr 1
            ring
          _ = _ := by rw [Real.rpow_one,Real.rpow_mul hN.le,Real.rpow_two]
      _ ≤ (n:ℝ)*η^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hη _) hN.le
  have hA₁ : (n*η^2)^(-α/8) ≤ (n:ℝ)^(-α*δ/4) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN _) hB (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul hN.le]
    congr 1
    ring
  have hA₂ : (n:ℝ)^(-θ) ≤ (n:ℝ)^(-α*δ/4) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by
      have hm := mul_pos (sub_pos.mpr hα₂) hδ
      dsimp [θ]
      nlinarith only [hδθ, hδ, hm])
  have hA₃ : (n:ℝ)^(-s/2)*η^(-α/2) ≤ (n:ℝ)^(-α*δ/4) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hf hη (by linarith))
      (Real.rpow_nonneg hN.le _)).trans_eq ?_
    rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    congr 1
    dsimp [s]
    ring
  linarith only [hA₁,hA₂,hA₃]

theorem smallBootstrap_errorBounds {α δ ε η : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (hδ : 0 < δ) (hδθ : δ < removalComparisonExponent p.toRemovalCutoff/2)
    (hδ₁ : δ < 1/2) (hε : ε ≤ δ/2) {n : ℕ} (hn : 0 < n)
    (hη : (n:ℝ)^(δ-1/2) ≤ η) :
    let s := α/2*(1-δ)
    let θ := removalComparisonExponent p.toRemovalCutoff
    0 < s ∧ s < α/2 ∧ 0 < η ∧ (n:ℝ)^(ε-s/α) ≤ η ∧
      (n*η^2)^(-α/8) + (n:ℝ)^(-θ) + (n:ℝ)^(-s/2)*η^(-α/2) ≤
        3*(n:ℝ)^(-α*δ/4) :=
  smallBootstrap_errorBounds_atCutoff hα p.toRemovalCutoff hδ hδθ hδ₁ hε hn hη

/-- `localsmallalpha`: absorb any fixed logarithmic exponent and prefactor
into the gap between the pointwise rate and the final local-law threshold. -/
theorem eventually_smallBootstrap_log_absorb_at_rate {α δ κ C a : ℝ} (hκ : κ < α*δ/4)
    (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log n)^C*(n:ℝ)^(-α*δ/4) ≤ a*(n:ℝ)^(-κ) := by
  have hD : 0 < α*δ/4-κ := sub_pos.mpr hκ
  have h := ((isLittleO_log_rpow_rpow_atTop C hD).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).bound
    (show 0 < a/C by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (0:ℝ)
  filter_upwards [h,hlog,eventually_ge_atTop (1:ℕ)] with n hn hnLog hn₁
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ Real.log (n:ℝ) := hnLog
  change ‖(Real.log (n:ℝ))^C‖ ≤ a/C*‖(n:ℝ)^(α*δ/4-κ)‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _), Real.norm_of_nonneg (Real.rpow_nonneg hN.le _)] at hn
  calc
    _ ≤ C*(a/C*(n:ℝ)^(α*δ/4-κ))*(n:ℝ)^(-α*δ/4) := by gcongr
    _ = _ := by
      rw [← mul_assoc C, show C*(a/C) = a by field_simp, mul_assoc, ← Real.rpow_add hN]
      congr 2
      ring

theorem eventually_smallBootstrap_log_absorb {α δ C a : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log n)^C*(n:ℝ)^(-α*δ/4) ≤ a*(n:ℝ)^(-α*δ/8) := by
  have hκ : α*δ/8 < α*δ/4 := by nlinarith only [mul_pos hα hδ]
  simpa only [show -(α*δ/8) = -α*δ/8 by ring] using
    eventually_smallBootstrap_log_absorb_at_rate hκ hC ha

end LevyProbe
