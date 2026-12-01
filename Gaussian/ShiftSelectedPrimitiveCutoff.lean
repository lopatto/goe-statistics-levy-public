module

public import Gaussian.TruncatedCauchyLabelPrimitive
public import Gaussian.ShiftSmoothCutoff
public import Gaussian.ShiftPrimitivePowerError

/-! The smooth primitive has a uniform slope and exactly vanishing far increments. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual smooth inner cutoff and label kernel have the first
derivative bounds used to linearize the two selected spectral statistics. -/
theorem exists_truncatedCauchyLabel_scaledCutoffSlope {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (time cutoff : ℝ≥0) (r : ℝ), 0 < time → time ≤ cutoff → (time:ℝ) ≤ r →
      let p := truncatedCauchyLabelDensity time ρ cutoff
      (∀ x, |scaledShiftCutoff r x*p x| ≤ C₀/(time:ℝ)) ∧
      LipschitzWith (Real.toNNReal (C₁/(time:ℝ)^2)) (fun x => scaledShiftCutoff r x*p x) := by
  obtain ⟨Ccut,hCcut,hCut⟩ := exists_deriv_scaledShiftCutoff_le
  obtain ⟨C₀,C₁,hC₀,hC₁,hProfile⟩ := exists_truncatedCauchyLabelCutoffSlope_bounds hρ
  refine ⟨C₀,Ccut*C₀+C₁,hC₀,by positivity,?_⟩
  intro time cutoff r ht htc hr p
  have ht' : 0 < (time:ℝ) := ht
  have hr' : 0 < r := ht'.trans_le hr
  let K := Real.toNNReal (Ccut/r)
  have hK : (K:ℝ) = Ccut/r := Real.coe_toNNReal _ (by positivity)
  have hLip : LipschitzWith K (scaledShiftCutoff r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ => (contDiff_scaledShiftCutoff r).differentiable (by simp) z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hCut r hr' z)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.dist_eq,Real.norm_eq_abs,hK] using h
  obtain ⟨hValue,hSlope⟩ := hProfile time cutoff (scaledShiftCutoff r) K ht htc hLip
    (fun x => by rw [abs_of_nonneg (scaledShiftCutoff_mem_Icc r x).1]; exact (scaledShiftCutoff_mem_Icc r x).2)
  have hCoef : (K:ℝ)*C₀/(time:ℝ)+C₁/(time:ℝ)^2 ≤ (Ccut*C₀+C₁)/(time:ℝ)^2 := by
    rw [hK]
    calc
      _ ≤ (Ccut/(time:ℝ))*C₀/(time:ℝ)+C₁/(time:ℝ)^2 := add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hCcut.le ht' hr) hC₀.le) ht'.le) le_rfl
      _ = _ := by ring
  exact ⟨hValue,hSlope.weaken (Real.toNNReal_mono hCoef)⟩

/-- Both endpoints of a primitive increment on the same side of the
cutoff make that increment exactly zero. -/
theorem scaledCutoffShiftPrimitive_sub_eq_zero_of_same_side
    {p : ℝ → ℝ} (hp : Continuous p) {r x a : ℝ} (hr : 0 < r)
    (hSide : (x ≤ -(2*r) ∧ a ≤ -(2*r)) ∨ (2*r ≤ x ∧ 2*r ≤ a)) :
    cutoffShiftPrimitive (scaledShiftCutoff r) p x-cutoffShiftPrimitive (scaledShiftCutoff r) p a = 0 := by
  apply cutoffShiftPrimitive_sub_eq_zero_of_slope_eq_zero (contDiff_scaledShiftCutoff r).continuous hp
  intro u hu
  have hU : 2*r ≤ |u| := by
    rcases hSide with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · have huL : u ≤ -(2*r) := hu.2.trans (max_le ha hx)
      have hu₀ : u ≤ 0 := huL.trans (by linarith only [hr])
      rw [abs_of_nonpos hu₀]
      linarith only [huL]
    · have huR : 2*r ≤ u := (le_min ha hx).trans hu.1
      have hu₀ : 0 ≤ u := (by positivity : 0 ≤ 2*r).trans huR
      rwa [abs_of_nonneg hu₀]
  rw [scaledShiftCutoff_eq_zero hr hU,zero_mul]

/-- Ordered physical or unfolded arrays need rigidity only on a finite
selected collar. All more distant increments of the cutoff primitive vanish. -/
theorem sum_scaledCutoffShiftPrimitive_sub_eq_of_ordered_collars
    {n : ℕ} (sites : Finset (Fin n)) {lo hi : Fin n} {x a : Fin n → ℝ}
    {p : ℝ → ℝ} (hp : Continuous p) {r : ℝ} (hr : 0 < r)
    (hSites : Finset.Icc lo hi ⊆ sites) (hx : Monotone x) (ha : Monotone a)
    (hLo : x lo ≤ -(2*r) ∧ a lo ≤ -(2*r)) (hHi : 2*r ≤ x hi ∧ 2*r ≤ a hi) :
    let G := cutoffShiftPrimitive (scaledShiftCutoff r) p
    (∑ j : Fin n, (G (x j)-G (a j))) = ∑ j ∈ sites, (G (x j)-G (a j)) := by
  intro G
  refine (Finset.sum_subset (Finset.subset_univ sites) ?_).symm
  intro j _ hj
  have hOut : j ∉ Finset.Icc lo hi := fun h => hj (hSites h)
  apply scaledCutoffShiftPrimitive_sub_eq_zero_of_same_side hp hr
  by_cases hL : j < lo
  · exact Or.inl ⟨(hx hL.le).trans hLo.1,(ha hL.le).trans hLo.2⟩
  · have hR : hi < j := lt_of_not_ge fun hle => hOut (Finset.mem_Icc.mpr ⟨le_of_not_gt hL,hle⟩)
    exact Or.inr ⟨hHi.1.trans (hx hR.le),hHi.2.trans (ha hR.le)⟩

end LevyProbe
