module

public import Gaussian.LSYShiftLogDamping

/-! The Fourier and label windows have simultaneous positive power reserves. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- LSY (7.37), with the actual factorial order in the cardinality loss.
The label window can be chosen below any previously fixed observation
width, after fixing the Fourier cutoff and all preliminary estimates. -/
theorem exists_lsy_shift_rate_powers {k : ℕ}
    {δobs η σ cx cz xRate zRate kernelRate : ℝ}
    (hObs : 0 < δobs) (hη₄ : η < 1/4)
    (hσ : 0 < σ) (hcx : 0 < cx) (hcz : 0 < cz)
    (hX : 0 < xRate) (hZ : η < zRate) (hKernel : η < kernelRate) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < δobs ∧ δ < 1/2 ∧ 0 < ρ ∧
      let γ := ((k+1:ℕ):ℝ)*δ
      ρ+η ≤ 1/4 ∧ ρ+η+γ < kernelRate ∧ ρ+η+γ < zRate ∧ ρ+γ < xRate ∧
      ρ+γ < 2*Real.pi^2*cx*σ^2 ∧ ρ+γ < 2*Real.pi^2*cz*σ^2 := by
  let wx := 2*Real.pi^2*cx*σ^2
  let wz := 2*Real.pi^2*cz*σ^2
  let m := min (1/4-η) (min (kernelRate-η) (min (zRate-η) (min xRate (min wx wz))))
  let ρ := m/4
  let K := ((k+1:ℕ):ℝ)
  let δ := min (min δobs (1/2)/2) (ρ/(4*K))
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have hx : 0 < wx := by dsimp only [wx]; positivity
  have hz : 0 < wz := by dsimp only [wz]; positivity
  have hm : 0 < m := lt_min (sub_pos.mpr hη₄)
    (lt_min (sub_pos.mpr hKernel) (lt_min (sub_pos.mpr hZ) (lt_min hX (lt_min hx hz))))
  have hρ : 0 < ρ := div_pos hm (by norm_num)
  have hδ : 0 < δ := lt_min (half_pos (lt_min hObs (by norm_num))) (by positivity)
  have hδObs : δ < δobs := (min_le_left _ _).trans_lt
    ((half_lt_self (lt_min hObs (by norm_num : 0 < (1:ℝ)/2))).trans_le (min_le_left _ _))
  have hδHalf : δ < 1/2 := (min_le_left _ _).trans_lt
    ((half_lt_self (lt_min hObs (by norm_num : 0 < (1:ℝ)/2))).trans_le (min_le_right _ _))
  have hγ : K*δ ≤ ρ/4 := calc
    _ ≤ K*(ρ/(4*K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    _ = _ := by field_simp
  have hm₄ : m ≤ 1/4-η := min_le_left _ _
  have hmK : m ≤ kernelRate-η := (min_le_right _ _).trans (min_le_left _ _)
  have hmZ : m ≤ zRate-η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmX : m ≤ xRate := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hmW : m ≤ min wx wz := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : ρ+K*δ < m := by
    have hEq : ρ = m/4 := rfl
    linarith only [hEq,hγ,hm]
  refine ⟨δ,ρ,hδ,hδObs,hδHalf,hρ,?_⟩
  intro γ
  have hγEq : γ = K*δ := rfl
  have hρm : ρ ≤ m := by dsimp only [ρ]; linarith only [hm]
  have hwx := hmW.trans (min_le_left wx wz)
  have hwz := hmW.trans (min_le_right wx wz)
  exact ⟨by linarith only [hρm,hm₄],by linarith only [hsmall,hmK,hγEq],
    by linarith only [hsmall,hmZ,hγEq],by linarith only [hsmall,hmX,hγEq],
    hγEq ▸ hsmall.trans_le hwx,hγEq ▸ hsmall.trans_le hwz⟩

end LevyProbe
