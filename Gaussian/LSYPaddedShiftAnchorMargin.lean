module

public import Gaussian.ShortRangeDuhamelPowerScales

/-! The shift cutoff fits inside both actual and classical padded anchor energies. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The initial rigidity error and twice the physical cutoff radius fit
inside a fixed fraction of the reference bulk radius. The reference
smoothing power supplies the required lower bound on that radius. -/
theorem eventually_lsy_shift_cutoff_anchor_margin {ωref ω₁ ε ξ c : ℝ}
    (hc : 0 < c) (hTime : ω₁+ε < (1+ωref)/2) (hRigidity : ξ < (1+ωref)/2) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ, 0 < G → (n:ℝ)^ωref/(n:ℝ) ≤ G^2 →
      2*((n:ℝ)^(ω₁-1)*(n:ℝ)^ε)+(n:ℝ)^(ξ-1) ≤ c*G := by
  let q := max (ω₁+ε) ξ
  let b := (1+ωref)/2
  have hSlack : 0 < b-q := sub_pos.mpr (max_lt hTime hRigidity)
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_shortRangeConstant_le_nat_rpow (3/c) hSlack]
    with n hn hPower
  intro G hG hReference
  let N := (n:ℝ)
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hGpower : N^(b-1) ≤ G := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hN.le _) hG.le).mp
    rw [← Real.rpow_mul_natCast hN.le,show (b-1)*((2:ℕ):ℝ) = ωref-1 by unfold b; push_cast; ring,
      Real.rpow_sub hN,Real.rpow_one]
    exact hReference
  have hScale : 3 ≤ c*N^(b-q) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hPower
  have hRadius : N^(ω₁-1)*N^ε ≤ N^(q-1) := by
    rw [← Real.rpow_add hN,show ω₁-1+ε=ω₁+ε-1 by ring]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right (le_max_left _ _) 1)
  have hCount : N^(ξ-1) ≤ N^(q-1) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right (le_max_right _ _) 1)
  calc
    _ ≤ 3*N^(q-1) := by linarith only [hRadius,hCount]
    _ ≤ (c*N^(b-q))*N^(q-1) := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg hN.le _)
    _ = c*N^(b-1) := by rw [mul_assoc,← Real.rpow_add hN,show (b-q)+(q-1)=b-1 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hGpower hc.le

/-- The support leaves both actual and classical anchor values on their
respective tails, so monotonicity removes all more distant terms. -/
theorem lsy_shift_anchor_tail_of_rigidity {R E G xL xU γL γU : ℝ}
    (hE : 0 ≤ E) (hRoom : 2*R+E ≤ G) (hL : γL ≤ -G) (hU : G ≤ γU)
    (hxL : |xL-γL| ≤ E) (hxU : |xU-γU| ≤ E) :
    (xL ≤ -(2*R) ∧ γL ≤ -(2*R)) ∧ (2*R ≤ xU ∧ 2*R ≤ γU) := by
  have hUpper := (le_abs_self (xL-γL)).trans hxL
  have hLower := (neg_le_abs (xU-γU)).trans hxU
  exact ⟨⟨by linarith only [hUpper,hL,hRoom],by linarith only [hL,hRoom,hE]⟩,
    ⟨by linarith only [hLower,hU,hRoom],by linarith only [hU,hRoom,hE]⟩⟩

/-- The source cutoff exponent leaves strict room under the comparison's
reference-height constraint. -/
theorem lsy_shift_source_cutoff_exponent_fits {ωref ω₁ : ℝ} (hRef : 0 ≤ ωref)
    (h₁ : ω₁ ≤ (1+ωref)/4) : ω₁+ω₁/150 < (1+ωref)/2 := by
  linarith only [hRef,h₁]

end LevyProbe
