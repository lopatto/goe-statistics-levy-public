module

public import Gaussian.LSYInterpolationInitialSeparation

/-! Power-law errors and the diffusive displacement fit the fixed bulk fractions. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- A fixed-gap bulk contraction leaves a symmetric physical interval
around every allowed ranked energy. -/
theorem lsy_scaledBulkWindow_buffer
    {q q' a G L H E : ℝ} (hq : q < q') (ha : 0 < a) (hG : 0 < G)
    (hL : L ≤ -(a*G)) (hH : a*G ≤ H) (hE : E ∈ Icc (q*L) (q*H)) :
    let r := (q'-q)*a/4*G
    0 < r ∧ Ioo (E-2*r) (E+2*r) ⊆ Ioo (q'*L) (q'*H) ∧
      E ∈ Ioo (q'*L) (q'*H) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hLow := mul_le_mul_of_nonneg_left hL (sub_pos.mpr hq).le
  have hUp := mul_le_mul_of_nonneg_left hH (sub_pos.mpr hq).le
  have hEq : (q'-q)*(a*G)=4*r := by unfold r; ring
  have hA : q'*L ≤ E-2*r := by nlinarith only [hE.1,hLow,hEq,hr]
  have hB : E+2*r ≤ q'*H := by nlinarith only [hE.2,hUp,hEq,hr]
  exact ⟨hr,fun y hy => ⟨hA.trans_lt hy.1,hy.2.trans_le hB⟩,
    ⟨hA.trans_lt (by linarith only [hr]),(by linarith only [hr] : E < E+2*r).trans_le hB⟩⟩

/-- In the original time window both the particle matching and the
classical displacement fit any strictly interior bulk margin. -/
theorem eventually_lsy_interpolation_rigidity_margins
    {δ β ε q a d U c L : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2)
    (hε : 0 ≤ ε) (hε₁ : ε < 1/2) (hq : q < 1) (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (hU : 0 ≤ U) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ T : ℝ,
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → (n : ℝ)^δ*g ≤ t₀ →
      t₀ ≤ (n : ℝ)^(-δ)*G^2 → T ≤ t₀ →
      (n : ℝ)^(β-1) < (1-q)*a*G ∧ Real.sqrt T < d*G ∧
        2*U*Real.sqrt T < c*L*G ∧ (n : ℝ)^(ε-1) ≤ L*G := by
  let a₁ := min ((1-q)*a/2) (min (d/2) (c*L/(2*(2*U+1))))
  have ha₁ : 0 < a₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  filter_upwards [eventually_lsy_interpolation_initial_separation hδ hβ hβ₁ (L := 0) le_rfl ha₁,
    eventually_lsy_interpolation_initial_separation hδ hε hε₁ (L := 0) le_rfl hL]
    with n hβSmall hεSmall
  intro G g t₀ T hG hG₁ hg hT₀ hT₁ hT
  obtain ⟨_,_,_,_,_,hSqrt,hMatch⟩ := hβSmall G g t₀ hG hG₁ hg hT₀ hT₁
  have hM : (n : ℝ)^(β-1) ≤ a₁*G := by simpa only [zero_div,add_zero] using hMatch
  have hS : Real.sqrt T ≤ a₁*G :=
    (Real.sqrt_le_sqrt hT).trans (by linarith only [hSqrt,Real.sqrt_nonneg t₀])
  have hQ : a₁*G ≤ ((1-q)*a*G)/2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hG.le).trans_eq (by ring)
  have hD : a₁*G ≤ (d*G)/2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hG.le).trans_eq (by ring)
  have hU₁ : a₁ ≤ c*L/(2*(2*U+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hU₂ : (2*U+1)*a₁ ≤ c*L/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(2*U+1))).1 hU₁
    nlinarith only [h]
  have hU₃ : 2*U*Real.sqrt T ≤ c*L*G/2 := by
    have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*U by positivity)
    have h' := mul_le_mul_of_nonneg_right hU₂ hG.le
    nlinarith only [h,h',show 0 ≤ a₁*G by positivity]
  have hε' := (hεSmall G g t₀ hG hG₁ hg hT₀ hT₁).2.2.2.2.2.2
  exact ⟨hM.trans_lt (hQ.trans_lt (half_lt_self (by positivity))),
    hS.trans_lt (hD.trans_lt (half_lt_self (by positivity))),
    hU₃.trans_lt (half_lt_self (by positivity)),by simpa only [zero_div,add_zero] using hε'⟩

end LevyProbe
