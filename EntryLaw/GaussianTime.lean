module

public import EntryLaw.TruncatedMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The conditioning probability and the variance time of the Gaussian component. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `t`: the denominator is bounded away from zero at any cutoff above the
natural entry scale. The closed complementary tail includes equality. -/
theorem eventually_half_le_scaledEntryLaw_real_cutoff {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ < 1 / α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ (scaledEntryLaw law n).real {x | |x| < (n : ℝ) ^ (-ρ)} := by
  obtain ⟨_, c₂, _, hc₂, htail⟩ := scaledEntryLaw_tail_bounds hα law
  have hpow : 0 < 1 - ρ * α := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hα).mp hρ
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ * α)) atTop atTop :=
    (tendsto_rpow_atTop hpow).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (eventually_ge_atTop (2 * c₂))]
    with n hn hnval
  let μ := scaledEntryLaw law n
  let R := (n : ℝ) ^ (-ρ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hNscale : (n : ℝ) * R ^ α = (n : ℝ) ^ (1 - ρ * α) := by
    dsimp only [R]
    rw [← Real.rpow_mul hn'.le]
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    congr 1
    ring
  have hbound : μ.real {x | R ≤ |x|} ≤ 1 / 2 := by
    refine (htail n hn R hR.le).2.trans ?_
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hNscale]
    linarith
  have hcomp : {x : ℝ | |x| < R} = {x | R ≤ |x|}ᶜ := by
    ext x
    simp [not_le]
  have hmeas : MeasurableSet {x : ℝ | R ≤ |x|} :=
    measurableSet_le measurable_const (by fun_prop)
  change 1 / 2 ≤ μ.real {x : ℝ | |x| < R}
  rw [hcomp, measureReal_compl hmeas, probReal_univ]
  linarith

/-- `t0estimate`: the Gaussian variance time has the power
\(N^{(\alpha-2)\nu}\), with a uniform positive lower bound after rescaling. -/
theorem gaussianTime_bounds {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      c * (n : ℝ) ^ ((α - 2) * p.ν) ≤ gaussianTime p law n ∧
      gaussianTime p law n ≤ C * (n : ℝ) ^ ((α - 2) * p.ν) := by
  obtain ⟨c, C, L, hc, hC, hL, hm⟩ := scaledEntryLaw_truncated_rpow_bounds hα.1 hα.2 law
  have hν : 0 < 1 / α - p.ν := by linarith [p.ν_eq, p.b_pos]
  have hρ : p.ρ < 1 / α := p.ρ_lt_ν.trans (sub_pos.mp hν)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / α - p.ν)) atTop atTop :=
    (tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop L))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_half_le_scaledEntryLaw_real_cutoff hα.1 hρ law)
  refine ⟨c, 2 * C, hc, by positivity, max N₁ N₂, ?_⟩
  intro n hn hnpos
  let μ := scaledEntryLaw law n
  let R := (n : ℝ) ^ (-p.ν)
  let d := μ.real {x | |x| < (n : ℝ) ^ (-p.ρ)}
  let M := ∫ x in {x : ℝ | |x| < R}, x ^ 2 ∂μ
  let B := (n : ℝ) ^ ((α - 2) * p.ν)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hRbound : L * (n : ℝ) ^ (-1 / α) ≤ R := by
    have h := mul_le_mul_of_nonneg_right (hN₁ n ((le_max_left _ _).trans hn))
      (Real.rpow_nonneg hn'.le (-1 / α))
    rw [← Real.rpow_add hn', show (1 / α - p.ν) + -1 / α = -p.ν by ring] at h
    exact h
  have hd₁ : 1 / 2 ≤ d := hN₂ n ((le_max_right _ _).trans hn)
  have hd₀ : 0 < d := by linarith
  have hd₂ : d ≤ 1 := by
    change μ.real {x : ℝ | |x| < (n : ℝ) ^ (-p.ρ)} ≤ 1
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hMM : (∫ x in {x : ℝ | |x| < R}, |x| ^ (2 : ℝ) ∂μ) = M := by
    simp [M, sq_abs]
  obtain ⟨hup, hlo⟩ := hm n hnpos R hR
  specialize hlo hRbound
  rw [hMM] at hup hlo
  have hB : R ^ (2 - α) = B := by
    dsimp only [R, B]
    rw [← Real.rpow_mul hn'.le]
    congr 1
    ring
  rw [hB] at hup hlo
  have hLo : c * B ≤ (n : ℝ) * M := by
    calc
      c * B = (n : ℝ) * (c / n * B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hn'.le
  have hUp : (n : ℝ) * M ≤ C * B := by
    calc
      (n : ℝ) * M ≤ (n : ℝ) * (C / n * B) := mul_le_mul_of_nonneg_left hup hn'.le
      _ = _ := by field_simp
  have hCB : 0 ≤ C * B := mul_nonneg hC.le (Real.rpow_nonneg hn'.le _)
  have hcB : 0 ≤ c * B := mul_nonneg hc.le (Real.rpow_nonneg hn'.le _)
  change c * B ≤ (n : ℝ) * M / d ∧ (n : ℝ) * M / d ≤ 2 * C * B
  constructor
  · exact (le_div_iff₀ hd₀).mpr ((mul_le_of_le_one_right hcB hd₂).trans hLo)
  · refine (div_le_iff₀ hd₀).mpr (hUp.trans ?_)
    have h := mul_le_mul_of_nonneg_left hd₁ hCB
    nlinarith

/-- `t0estimate`: the Gaussian variance time tends to zero with the stated cutoffs. -/
theorem tendsto_gaussianTime_zero {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) :
    Tendsto (gaussianTime p law) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, _, N₀, hN₀⟩ := gaussianTime_bounds hα p law
  have hν := p.ρ_pos.trans p.ρ_lt_ν
  have hexp : 0 < (2 - α) * p.ν := mul_pos (sub_pos.mpr hα.2) hν
  have hpower : Tendsto (fun n : ℕ => (n : ℝ) ^ ((α - 2) * p.ν)) atTop (𝓝 0) := by
    rw [show (α - 2) * p.ν = -((2 - α) * p.ν) by ring]
    exact (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun n : ℕ => C * (n : ℝ) ^ ((α - 2) * p.ν)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    exact (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hN₀ n hn hnpos).1
  · filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    exact (hN₀ n hn hnpos).2

/-- `t0estimate`, `eta0rregular`: strict gaps on both exponents absorb
the fixed multiplicative constants, as in the Gaussian-flow time conditions. -/
theorem eventually_gaussianTime_between_powers {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) {lo hi : ℝ}
    (hlo : lo < (α - 2) * p.ν) (hhi : (α - 2) * p.ν < hi) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ lo < gaussianTime p law n ∧
      gaussianTime p law n < (n : ℝ) ^ hi := by
  obtain ⟨c, C, hc, _, N₀, hN₀⟩ := gaussianTime_bounds hα p law
  let e := (α - 2) * p.ν
  have hleft : Tendsto (fun n : ℕ => (n : ℝ) ^ (e - lo)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlo)).comp tendsto_natCast_atTop_atTop
  have hright : Tendsto (fun n : ℕ => (n : ℝ) ^ (hi - e)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hhi)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ),
    hleft.eventually (eventually_gt_atTop c⁻¹), hright.eventually (eventually_gt_atTop C)]
    with n hn hnpos hlow hupp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hleft' : 1 < c * (n : ℝ) ^ (e - lo) := by
    simpa only [mul_inv_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left hlow hc
  have h₁ : (n : ℝ) ^ lo < c * (n : ℝ) ^ e := by
    calc
      (n : ℝ) ^ lo = (n : ℝ) ^ lo * 1 := (mul_one _).symm
      _ < (n : ℝ) ^ lo * (c * (n : ℝ) ^ (e - lo)) :=
        mul_lt_mul_of_pos_left hleft' (Real.rpow_pos_of_pos hn' _)
      _ = c * (n : ℝ) ^ e := by
        rw [mul_left_comm, ← Real.rpow_add hn', show lo + (e - lo) = e by ring]
  have h₂ : C * (n : ℝ) ^ e < (n : ℝ) ^ hi := by
    calc
      C * (n : ℝ) ^ e < (n : ℝ) ^ (hi - e) * (n : ℝ) ^ e :=
        mul_lt_mul_of_pos_right hupp (Real.rpow_pos_of_pos hn' _)
      _ = (n : ℝ) ^ hi := by rw [← Real.rpow_add hn', sub_add_cancel]
  exact ⟨h₁.trans_le (hN₀ n hn hnpos).1, (hN₀ n hn hnpos).2.trans_lt h₂⟩

/-- `t0estimate`: the Gaussian variance lies strictly between zero and one for large sizes. -/
theorem eventually_gaussianTime_pos_and_lt_one {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, 0 < gaussianTime p law n ∧ gaussianTime p law n < 1 := by
  obtain ⟨c, _, hc, _, N₀, hN₀⟩ := gaussianTime_bounds hα p law
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ),
    (tendsto_gaussianTime_zero hα p law).eventually (eventually_lt_nhds zero_lt_one)]
    with n hn hpos hlt
  exact ⟨(mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _)).trans_le (hN₀ n hn hpos).1,
    hlt⟩

end LevyProbe
