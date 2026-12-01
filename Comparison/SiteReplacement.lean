module

public import Comparison.SingleSiteResolvent
public import Reduction.Ensembles
import EntryLaw.GaussianTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two single-site replacements of Sections 4.2 and 4.3. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- `gammalambda`: retain only a large observed entry at the selected site. -/
def largeEntryAt {α : ℝ} (p : Cutoffs α) {n : ℕ} (x : UpperEntries n)
    (k : UpperIndex n) : ℝ :=
  if Real.rpow n (-p.ρ) ≤ |x k| then x k else 0

/-- `gammalambda`: the scalar Γ increment at the selected site. -/
def siteGamma {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) : ℝ :=
  γ * (xw.1 k - removed p xw.1 k) +
    Real.sqrt (1-γ^2) * Real.sqrt (gaussianTime p law n) * xw.2 k

/-- `gammalambda`: the scalar Λ increment at the selected site. -/
def siteLambda {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (x : UpperEntries n) (k : UpperIndex n) : ℝ :=
  removed p x k - largeEntryAt p x k

/-- `rresolventu`: D keeps the removed-matrix value at the selected site. -/
def removedSiteStart {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) : UpperEntries n :=
  Function.update (interpolate p law γ xw) k (removed p xw.1 k)

/-- `rresolventu`: E keeps only the large component at the selected site. -/
def largeSiteStart {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) : UpperEntries n :=
  Function.update (interpolate p law γ xw) k (largeEntryAt p xw.1 k)

/-- `gammalambda`: exact D replacement identity. -/
theorem removedSiteStart_eq_addAtSite {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) :
    removedSiteStart p law γ xw k =
      addAtSite (interpolate p law γ xw) k (-siteGamma p law γ xw k) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [removedSiteStart, addAtSite, interpolate, siteGamma]
  · simp [removedSiteStart, addAtSite, Function.update_of_ne hi, hi]

/-- `gammalambda`: exact E replacement identity. -/
theorem largeSiteStart_eq_addAtSite {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) :
    largeSiteStart p law γ xw k =
      addAtSite (interpolate p law γ xw) k (-(siteGamma p law γ xw k + siteLambda p xw.1 k)) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [largeSiteStart, addAtSite, interpolate, siteGamma, siteLambda]
    ring
  · simp [largeSiteStart, addAtSite, Function.update_of_ne hi, hi]

theorem abs_small_and_middle_le {α : ℝ} (p : Cutoffs α) {n : ℕ}
    (hn : 0 < n) (x : UpperEntries n) (k : UpperIndex n) :
    |x k-removed p x k| + |siteLambda p x k| ≤ Real.rpow n (-p.ρ) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 0 ≤ Real.rpow n (-p.ρ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hc : (n : ℝ)^(-p.ν) ≤ (n : ℝ)^(-p.ρ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg p.ρ_lt_ν.le)
  by_cases hi : (n : ℝ)^(-p.ρ) ≤ |x k|
  · have hs := hc.trans hi
    simpa [siteLambda, largeEntryAt, removed, Real.rpow_eq_pow, hi, hs] using hR
  · have habs : |x k| ≤ Real.rpow n (-p.ρ) := (not_le.mp hi).le
    by_cases hs : (n : ℝ)^(-p.ν) ≤ |x k|
    · simpa [siteLambda, largeEntryAt, removed, Real.rpow_eq_pow, hi, hs] using habs
    · simpa [siteLambda, largeEntryAt, removed, Real.rpow_eq_pow, hi, hs] using habs

/-- `l:RUresolvent`: the two comparison increments are controlled by the outer
cutoff, using the disjoint small and middle pieces of the entry. -/
theorem comparisonSiteIncrements_bounds {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (xw : UpperEntries n × UpperEntries n)
    (k : UpperIndex n) (ht : gaussianTime p law n ≤ 1)
    (hw : |xw.2 k| ≤ Real.rpow n (-p.ρ)) :
    |siteGamma p law γ xw k| + |siteLambda p xw.1 k| ≤ 2 * Real.rpow n (-p.ρ) := by
  have hsmall := abs_small_and_middle_le p hn xw.1 k
  have hmix₀ : 0 ≤ Real.sqrt (1-γ^2) * Real.sqrt (gaussianTime p law n) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmix₁ : Real.sqrt (1-γ^2) * Real.sqrt (gaussianTime p law n) ≤ 1 := by
    have hγ' := Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg γ))
    have ht' := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_one] at hγ' ht'
    simpa only [one_mul] using mul_le_mul hγ' ht' (Real.sqrt_nonneg _) zero_le_one
  have hA : |γ * (xw.1 k - removed p xw.1 k)| ≤ |xw.1 k - removed p xw.1 k| := by
    rw [abs_mul, abs_of_nonneg hγ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hγ.2
  have hW : |Real.sqrt (1-γ^2) * Real.sqrt (gaussianTime p law n) * xw.2 k| ≤
      Real.rpow n (-p.ρ) := by
    rw [abs_mul, abs_of_nonneg hmix₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hmix₁).trans hw
  have hg := abs_add_le (γ * (xw.1 k - removed p xw.1 k))
    (Real.sqrt (1-γ^2) * Real.sqrt (gaussianTime p law n) * xw.2 k)
  unfold siteGamma
  linarith only [hsmall, hA, hW, hg]

/-- `l:RUresolvent`: on the entry and Gaussian good event both comparison
resolvents obey the prescribed entry and increment bounds. -/
theorem resolventEntry_siteReplacements_bounds {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) (E η B : ℝ)
    (hη : η ≠ 0) (hB : 0 ≤ B) (ht : gaussianTime p law n ≤ 1)
    (hw : |xw.2 k| ≤ Real.rpow n (-p.ρ))
    (hsmall : 4 * Real.rpow n (-p.ρ) * B ≤ 1/2)
    (hG : ∀ i j, ‖resolventEntry (interpolate p law γ xw) i j E η‖ ≤ B) :
    ∀ i j,
      ‖resolventEntry (removedSiteStart p law γ xw k) i j E η‖ ≤ 2*B ∧
      ‖resolventEntry (largeSiteStart p law γ xw k) i j E η‖ ≤ 2*B ∧
      ‖resolventEntry (removedSiteStart p law γ xw k) i j E η -
        resolventEntry (interpolate p law γ xw) i j E η‖ ≤ 4 * |siteGamma p law γ xw k| * B^2 ∧
      ‖resolventEntry (largeSiteStart p law γ xw k) i j E η -
        resolventEntry (interpolate p law γ xw) i j E η‖ ≤ 8 * Real.rpow n (-p.ρ) * B^2 := by
  let Γ := siteGamma p law γ xw k
  let Λ := siteLambda p xw.1 k
  let r := Real.rpow n (-p.ρ)
  have hSum : |Γ|+|Λ| ≤ 2*r := comparisonSiteIncrements_bounds p law hn hγ xw k ht hw
  have hΓ : |-Γ| ≤ 2*r := by
    rw [abs_neg]
    exact (le_add_of_nonneg_right (abs_nonneg Λ)).trans hSum
  have hΓΛ : |-(Γ+Λ)| ≤ 2*r := by
    rw [abs_neg]
    exact (abs_add_le ..).trans hSum
  have hδ {v : ℝ} (hv : |v| ≤ 2*r) : 2*|v| *B ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
    nlinarith only [h, hsmall]
  have hR := resolventEntry_addAtSite_bounds (interpolate p law γ xw) k (-Γ)
    E η B hη hB (hδ hΓ) hG
  have hU := resolventEntry_addAtSite_bounds (interpolate p law γ xw) k (-(Γ+Λ))
    E η B hη hB (hδ hΓΛ) hG
  rw [removedSiteStart_eq_addAtSite, largeSiteStart_eq_addAtSite]
  intro i j
  refine ⟨hR.1 i j, hU.1 i j, ?_, ?_⟩
  · simpa only [abs_neg, Γ] using hR.2 i j
  · refine (hU.2 i j).trans ?_
    have h := mul_le_mul_of_nonneg_right hΓΛ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg B))
    change 4 * |-(Γ+Λ)| * B^2 ≤ 8*r*B^2
    nlinarith only [h]

/-- `l:RUresolvent`: the deterministic admissibility conditions hold for the
manuscript scale and the exact Gaussian variance time. -/
theorem eventually_siteReplacement_scales {α ε : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) (hερ : ε < p.ρ) :
    ∀ᶠ n : ℕ in atTop, gaussianTime p law n ≤ 1 ∧
      4 * Real.rpow n (-p.ρ) * Real.rpow n ε ≤ 1/2 := by
  have hdecay : Tendsto (fun n : ℕ => (n : ℝ)^(-(p.ρ-ε))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hερ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_gaussianTime_pos_and_lt_one hα p law,
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with n hn ht hs
  refine ⟨ht.2.le, ?_⟩
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change 4 * ((n : ℝ)^(-p.ρ)) * ((n : ℝ)^ε) ≤ 1/2
  rw [mul_assoc, ← Real.rpow_add hN, show -p.ρ+ε = -(p.ρ-ε) by ring]
  exact (mul_le_mul_of_nonneg_left hs.le (by norm_num : (0 : ℝ) ≤ 4)).trans (by norm_num)

end LevyProbe
