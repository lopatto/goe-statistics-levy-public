module

public import Comparison.SiteReplacement
public import Comparison.SiteTestDerivative

/-! Geometry of the real and imaginary coordinate vectors along a site update. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private theorem addAtSite_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (a b : ℝ) : addAtSite (addAtSite x k a) k b = addAtSite x k (a+b) := by
  funext i
  by_cases h : i = k
  · subst i
    simp [addAtSite, add_assoc]
  · simp [addAtSite, h]

private theorem abs_sub_right_endpoint_le {x b : ℝ} (hx : x ∈ uIcc 0 b) :
    |x-b| ≤ |b| := by
  rcases le_total 0 b with hb | hb
  · rw [uIcc_of_le hb] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg hb]
    linarith [hx.1]
  · rw [uIcc_of_ge hb] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos hb]
    linarith [hx.2]

/-- All intermediate matrices in both Taylor segments are obtained by
changing the original interpolating site by at most the sum of the two increments. -/
theorem comparisonSitePath_entry_bounds {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n)
    (E η B : ℝ) (hη : η ≠ 0) (hB : 0 ≤ B) (ht : gaussianTime p law n ≤ 1)
    (hw : |xw.2 k| ≤ Real.rpow n (-p.ρ))
    (hsmall : 4 * Real.rpow n (-p.ρ) * B ≤ 1/2)
    (hG : ∀ i j, ‖resolventEntry (interpolate p law γ xw) i j E η‖ ≤ B) :
    let x := interpolate p law γ xw
    let R := removedSiteStart p law γ xw k
    let U := largeSiteStart p law γ xw k
    let Γ := siteGamma p law γ xw k
    let Λ := siteLambda p xw.1 k
    (∀ s ∈ uIcc 0 Γ, ∀ i j,
      ‖resolventEntry (addAtSite R k s) i j E η‖ ≤ 2*B ∧
      ‖resolventEntry (addAtSite R k s) i j E η - resolventEntry x i j E η‖ ≤
        8 * Real.rpow n (-p.ρ) * B^2) ∧
    (∀ s ∈ uIcc 0 Λ, ∀ i j,
      ‖resolventEntry (addAtSite U k s) i j E η‖ ≤ 2*B ∧
      ‖resolventEntry (addAtSite U k s) i j E η - resolventEntry x i j E η‖ ≤
        8 * Real.rpow n (-p.ρ) * B^2) := by
  let x := interpolate p law γ xw
  let r := Real.rpow n (-p.ρ)
  let Γ := siteGamma p law γ xw k
  let Λ := siteLambda p xw.1 k
  have hΓΛ : |Γ|+|Λ| ≤ 2*r := comparisonSiteIncrements_bounds p law hn hγ xw k ht hw
  have hentry (v : ℝ) (hv : |v| ≤ 2*r) (i j : Fin n) :
      ‖resolventEntry (addAtSite x k v) i j E η‖ ≤ 2*B ∧
      ‖resolventEntry (addAtSite x k v) i j E η - resolventEntry x i j E η‖ ≤ 8*r*B^2 := by
    have hδ : 2 * |v| * B ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_right hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
      nlinarith only [h, hsmall]
    have h := resolventEntry_addAtSite_bounds x k v E η B hη hB hδ hG
    refine ⟨h.1 i j, (h.2 i j).trans ?_⟩
    have hm := mul_le_mul_of_nonneg_right hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg B))
    nlinarith only [hm]
  dsimp only
  constructor
  · intro s hs i j
    have h : |-Γ+s| ≤ 2*r := by
      rw [show -Γ+s = s-Γ by ring]
      exact (abs_sub_right_endpoint_le hs).trans ((le_add_of_nonneg_right (abs_nonneg Λ)).trans hΓΛ)
    rw [removedSiteStart_eq_addAtSite, addAtSite_addAtSite]
    exact hentry _ h i j
  · intro s hs i j
    have h : |-(Γ+Λ)+s| ≤ 2*r := by
      rw [show -(Γ+Λ)+s = (s-Λ)+(-Γ) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_neg, add_comm]
      exact (add_le_add le_rfl (abs_sub_right_endpoint_le hs)).trans hΓΛ
    rw [largeSiteStart_eq_addAtSite, addAtSite_addAtSite]
    exact hentry _ h i j

/-- The coordinate projections preserve the entry cap and the maximum
distance from the original interpolating coordinate vector. -/
theorem projectedSiteCoordinates_bounds {n m : ℕ} (x y : UpperEntries n)
    (k : UpperIndex n) (E η : Fin m → ℝ) (proj : Fin m → Bool)
    (i j : Fin m → Fin n) (s B D : ℝ) (hD : 0 ≤ D)
    (hentry : ∀ a, ‖resolventEntry (addAtSite x k s) (i a) (j a) (E a) (η a)‖ ≤ B)
    (hnear : ∀ a, ‖resolventEntry (addAtSite x k s) (i a) (j a) (E a) (η a) -
      resolventEntry y (i a) (j a) (E a) (η a)‖ ≤ D) :
    let q := projectedSiteCoordinates x k E η proj i j s
    let q₀ := fun a =>
      let z := resolventEntry y (i a) (j a) (E a) (η a)
      if proj a then z.im else z.re
    (∀ a, |q a| ≤ B) ∧ ‖q-q₀‖ ≤ D := by
  dsimp only
  constructor
  · intro a
    unfold projectedSiteCoordinates
    split
    · exact (Complex.abs_im_le_norm _).trans (hentry a)
    · exact (Complex.abs_re_le_norm _).trans (hentry a)
  · apply (pi_norm_le_iff_of_nonneg hD).2
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let z := resolventEntry (addAtSite x k s) (i a) (j a) (E a) (η a)
    let w := resolventEntry y (i a) (j a) (E a) (η a)
    by_cases h : proj a
    · simp only [projectedSiteCoordinates, h, if_true]
      simpa only [Complex.sub_im, z, w] using (Complex.abs_im_le_norm (z-w)).trans (hnear a)
    · simp only [projectedSiteCoordinates, h, Bool.false_eq_true, if_false]
      simpa only [Complex.sub_re, z, w] using (Complex.abs_re_le_norm (z-w)).trans (hnear a)

end LevyProbe
