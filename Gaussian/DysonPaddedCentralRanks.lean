module

public import Gaussian.DysonPaddedPairWindow
public import Gaussian.DysonPaddedDilation

/-! The common central rank chart of both native endpoint arrays. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The number of ranks above and below both native centers determines
a common exact interior chart of the enlarged system. -/
theorem exists_dysonPaddedRank_of_signed_offset {n r : ℕ} (center : Fin (n+1))
    (hLeft : r ≤ center.val) (hRight : center.val+r ≤ n)
    (j : Fin (2*n+1)) (hj : |(j.val:ℤ)-(n:ℤ)| ≤ (r:ℤ)) :
    ∃ i : Fin (n+1), dysonPaddedRank center i = j ∧
      (i.val:ℤ)-(center.val:ℤ) = (j.val:ℤ)-(n:ℤ) := by
  have hc := center.isLt
  have hj' := abs_le.1 hj
  have hRange : j ∈ range (dysonPaddedRank center) := by
    apply (mem_range_dysonPaddedRank_iff center j).2
    have hN : (n-center.val:ℕ) = n-center.val := rfl
    omega
  obtain ⟨i,hi⟩ := hRange
  refine ⟨i,hi,?_⟩
  have hv := congrArg Fin.val hi
  rw [dysonPaddedRank_val] at hv
  omega

/-- The reference profiles at equal signed rank offsets remain exact
through the simultaneous two-center affine interpolation. The distant
particles contribute no central rank error. -/
theorem abs_dysonPaddedPairStart_dilated_sub_profile_le {n r : ℕ}
    (center : Bool → Fin (n+1)) (hLeft : ∀ b, r ≤ (center b).val)
    (hRight : ∀ b, (center b).val+r ≤ n)
    (outer gap : ℝ) (d : Bool → Fin (n+1) → ℝ) (f : Bool → ℝ → ℝ)
    {ε α : ℝ} (hα : α ∈ Icc (0:ℝ) 1)
    (hErr : ∀ b (i : Fin (n+1)), |(i.val:ℤ)-(center b).val| ≤ (r:ℤ) →
      |d b i-f b ((i.val:ℝ)-(center b).val)| ≤ ε)
    (j : Fin (2*n+1)) (hj : |(j.val:ℤ)-(n:ℤ)| ≤ (r:ℤ)) :
    let a := dysonPaddedEnergyScale n
    let k := (j.val:ℝ)-(n:ℝ)
    |a*dysonPaddedPairStart center outer gap d α j-
      a*(α*f true k+(1-α)*f false k)| ≤ a*ε := by
  intro a k
  let g (b : Bool) := dysonPaddedStart (center b) (dysonPaddedAdaptiveOuter outer (d b)) gap (d b)
  have hG (b : Bool) : |g b j-f b k| ≤ ε := by
    obtain ⟨i,hi,hOffset⟩ := exists_dysonPaddedRank_of_signed_offset (center b) (hLeft b) (hRight b) j hj
    have hi' : |(i.val:ℤ)-(center b).val| ≤ (r:ℤ) := by rwa [hOffset]
    have hk : ((i.val:ℝ)-(center b).val) = k := by
      dsimp [k]
      exact_mod_cast hOffset
    change |dysonPaddedStart (center b) _ gap (d b) j-f b k| ≤ ε
    rw [← hi,dysonPaddedStart_native,← hk]
    exact hErr b i hi'
  have hA : 0 < a := dysonPaddedEnergyScale_pos n
  rw [← mul_sub,abs_mul,abs_of_pos hA]
  apply mul_le_mul_of_nonneg_left _ hA.le
  change |α*g true j+(1-α)*g false j-(α*f true k+(1-α)*f false k)| ≤ ε
  rw [show α*g true j+(1-α)*g false j-(α*f true k+(1-α)*f false k) =
    α*(g true j-f true k)+(1-α)*(g false j-f false k) by ring]
  calc
    _ ≤ |α*(g true j-f true k)|+|(1-α)*(g false j-f false k)| := abs_add_le _ _
    _ = α*|g true j-f true k|+(1-α)*|g false j-f false k| := by
      simp only [abs_mul,abs_of_nonneg hα.1,abs_of_nonneg (sub_nonneg.mpr hα.2)]
    _ ≤ α*ε+(1-α)*ε := add_le_add (mul_le_mul_of_nonneg_left (hG true) hα.1)
      (mul_le_mul_of_nonneg_left (hG false) (sub_nonneg.mpr hα.2))
    _ = _ := by ring

end LevyProbe
