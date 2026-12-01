module

public import Gaussian.ShortRangeNativeRigidityBudget

/-! The selected omitted force has a strictly microscopic integrated bound. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The same original omission estimate used for shortened-path rigidity
gains a negative power when the three source exponent separations are
strict. This is the integrated error used at the two α endpoints. -/
theorem exists_eventually_shortRange_native_omission_power
    {ξ ω₁ ωℓ ωA ωref C A : ℝ}
    (hTime : ω₁+ωA+ξ < ωref) (hCut : ω₁+ξ < ωℓ)
    (hHeight : ω₁+ξ < (1+ωref)/4) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G T ω : ℝ), 0 < G → 0 ≤ T → ωref ≤ ω →
      let N := (n:ℝ)
      N^ωref/N ≤ G^2 → T ≤ 10*N^ω₁/N →
      T*(C*(A*N^ξ)*(N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹)) ≤ N^(-1-c) := by
  let η := min (ωref-ω₁-ωA) (min (ωℓ-ω₁) ((1+ωref)/4-ω₁))
  let c := (η-ξ)/2
  have hη : ξ < η := lt_min (by linarith only [hTime])
    (lt_min (by linarith only [hCut]) (by linarith only [hHeight]))
  have hc : 0 < c := half_pos (sub_pos.mpr hη)
  have hξ' : ξ-η < -c := by unfold c; linarith only [hη]
  have hTime' : (ω₁+η)+ωA ≤ ωref := by
    have h := (min_le_left (ωref-ω₁-ωA) _ : η ≤ ωref-ω₁-ωA)
    linarith only [h]
  have hCut' : ω₁+η ≤ ωℓ := by
    have h : η ≤ ωℓ-ω₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hHeight' : ω₁+η ≤ (1+ωref)/4 := by
    have h : η ≤ (1+ωref)/4-ω₁ := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h]
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRange_native_rigidityBudget hξ' hTime' hCut' hHeight' hC hA] with n hn hBudget
  intro G T ω hG hT hω N hSmooth hUpper
  have hN : 0 < N := Nat.cast_pos.mpr hn
  let F := N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹
  let T' := 10*N^(ω₁+η)/N
  have hT' : 0 ≤ T' := by unfold T'; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hProduct : N^ω₁*N^ξ = N^(ω₁+η)*N^(ξ-η) := by
    rw [← Real.rpow_add hN,← Real.rpow_add hN]
    congr 1
    ring
  have hRes := hBudget G T' ω hG hT' hω hSmooth (le_refl T')
  have hRes' : T'*(C*(A*N^(ξ-η))*F) ≤ N^(-c)/N := by
    apply le_trans (le_add_of_nonneg_right (show 0 ≤ N^(ξ-η)/N by positivity))
    exact hRes
  calc
    _ ≤ (10*N^ω₁/N)*(C*(A*N^ξ)*F) :=
      mul_le_mul_of_nonneg_right hUpper (by positivity)
    _ = (10*C*A/N)*(N^ω₁*N^ξ)*F := by ring
    _ = (10*C*A/N)*(N^(ω₁+η)*N^(ξ-η))*F := by rw [hProduct]
    _ = T'*(C*(A*N^(ξ-η))*F) := by unfold T'; ring
    _ ≤ N^(-c)/N := hRes'
    _ = N^(-c)/N^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hN]; congr 1; ring

end LevyProbe
