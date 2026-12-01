module

public import Gaussian.DysonPaddedNormalizedLabelChart

/-! Interior padded labels select precisely the original true native particles. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A real padded label between the two embedded cutoff ranks translates
back into the same original closed rank chart. -/
theorem mapsTo_dysonPaddedLabel_native {n : ℕ} (c lo hi : Fin (n+1)) :
    MapsTo (fun u : ℝ => u-(n:ℝ)+(c:ℝ))
      (Icc (dysonPaddedRank c lo:ℝ) (dysonPaddedRank c hi:ℝ))
      (Icc (lo:ℝ) (hi:ℝ)) := by
  intro u hu
  have hShift : ((n-c.val:ℕ):ℝ) = (n:ℝ)-(c:ℝ) := Nat.cast_sub (by have := c.isLt; omega)
  have hl := dysonPaddedRank_real_sub c lo
  have hh := dysonPaddedRank_real_sub c hi
  rw [hShift] at hl hh
  exact ⟨by linarith only [hl,hu.1],by linarith only [hh,hu.2]⟩

/-- The endpoint-native matching errors are compressed by the exact
Jacobian, even with an arbitrary physical energy shift. -/
theorem abs_dysonPaddedCenteredInput_sub_label_le {n : ℕ} (c lo hi : Fin (n+1))
    (x : Fin (n+1) → ℝ) (f : ℝ → ℝ) {outer gap E e : ℝ}
    (hMatch : ∀ i ∈ Icc lo hi, |x i-E-f i| ≤ e)
    (j : Fin (2*n+1)) (hj : j ∈ Icc (dysonPaddedRank c lo) (dysonPaddedRank c hi)) :
    |dysonPaddedCenteredInput c outer gap E x j-dysonPaddedLabel c f j| ≤ dysonPaddedEnergyScale n*e := by
  have hjL : (dysonPaddedRank c lo).val ≤ j.val := hj.1
  have hjH : j.val ≤ (dysonPaddedRank c hi).val := hj.2
  rw [dysonPaddedRank_val] at hjL hjH
  have hHi := hi.isLt
  have hRange : j ∈ range (dysonPaddedRank c) :=
    (mem_range_dysonPaddedRank_iff c j).2 ⟨by omega,by omega⟩
  obtain ⟨i,rfl⟩ := hRange
  have hI : i ∈ Icc lo hi := ⟨(dysonPaddedRank c).le_iff_le.1 hj.1,(dysonPaddedRank c).le_iff_le.1 hj.2⟩
  rw [dysonPaddedLabel_apply_embedded]
  unfold dysonPaddedCenteredInput
  rw [dysonPaddedStart_native,← mul_sub,abs_mul,abs_of_pos (dysonPaddedEnergyScale_pos n)]
  exact mul_le_mul_of_nonneg_left (hMatch i hI) (dysonPaddedEnergyScale_pos n).le

/-- The compressed profile lies in the corresponding physical cutoff window. -/
theorem abs_dysonPaddedLabel_le_of_native {n : ℕ} (c lo hi : Fin (n+1))
    {f : ℝ → ℝ} {R : ℝ} (h : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |f u| ≤ R)
    (u : ℝ) (hu : u ∈ Icc (dysonPaddedRank c lo:ℝ) (dysonPaddedRank c hi:ℝ)) :
    |dysonPaddedLabel c f u| ≤ dysonPaddedEnergyScale n*R := by
  unfold dysonPaddedLabel
  rw [abs_mul,abs_of_pos (dysonPaddedEnergyScale_pos n)]
  exact mul_le_mul_of_nonneg_left (h _ (mapsTo_dysonPaddedLabel_native c lo hi hu))
    (dysonPaddedEnergyScale_pos n).le

end LevyProbe
