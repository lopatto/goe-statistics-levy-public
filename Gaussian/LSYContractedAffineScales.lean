module

public import Gaussian.AffineRegularStart

/-! The actual variance startup survives the contracted affine energy rectangle. -/

@[expose] public section

noncomputable section

open Filter Topology

namespace LevyProbe

/-- A fixed contraction and a bounded positive affine dilation preserve all
original variance-scale inequalities at a smaller fixed exponent. -/
theorem eventually_lsy_contracted_affine_scales {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let d := δ/8
    ∀ᶠ n : ℕ in atTop, ∀ a g G s : ℝ,
      1/A ≤ a → a ≤ A → 0 < G → G ≤ (n:ℝ)^(-δ) →
      (n:ℝ)^(δ-1) ≤ g → (n:ℝ)^(δ/2)*g ≤ s → s ≤ (n:ℝ)^(-δ/2)*G^2 →
      let r := a*(G/(4*A))
      let η := a*g
      let t := a^2*s
      0 < r ∧ r ≤ (n:ℝ)^(-d) ∧ (n:ℝ)^(d-1) ≤ η ∧ η ≤ (n:ℝ)^(-d) ∧
      (n:ℝ)^d*η ≤ t ∧ t ≤ (n:ℝ)^(-d)*r^2 ∧ 0 < t ∧ t ≤ 1 ∧ η ≤ 1 := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d < δ/2 := by unfold d; linarith only [hδ]
  have hdδ : d < δ := by unfold d; linarith only [hδ]
  have hA₀ := zero_lt_one.trans hA
  let q := min (1/A) ((4*A)^2)⁻¹
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hd₂)).comp hCast).eventually_le_const hq
  filter_upwards [eventually_ge_atTop (1:ℕ),hSmall] with n hn hSmall
  intro a g G s haLo haHi hG hGHi hg hsLo hsHi r η t
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ha : 0 < a := (by positivity : 0 < 1/A).trans_le haLo
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le hsLo
  have hSmall' : N^(d-δ/2) ≤ q := by simpa only [Function.comp_apply,neg_sub] using hSmall
  have hAbsorb : N^(d-δ/2) ≤ a := (hSmall'.trans (min_le_left _ _)).trans haLo
  have hGap : N^(d-δ/2) ≤ ((4*A)^2)⁻¹ := hSmall'.trans (min_le_right _ _)
  have hGrow : (n:ℝ)^(d-δ) ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])).trans hAbsorb
  have hr : 0 < r := by unfold r; positivity
  have hrG : r ≤ G := by
    unfold r
    calc
      _ ≤ A*(G/(4*A)) := mul_le_mul_of_nonneg_right haHi (by positivity)
      _ = G/4 := by field_simp [hA₀.ne']
      _ ≤ G := by linarith only [hG]
  have hdN : N^(-d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hd.le)
  have hrN : r ≤ N^(-d) := (hrG.trans hGHi).trans
    (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hdδ.le))
  have ht₀ : 0 < t := by unfold t; positivity
  have hηLo : N^(d-1) ≤ η := by
    calc
      _ = N^(d-δ)*N^(δ-1) := by rw [← Real.rpow_add hN,show d-δ+(δ-1)=d-1 by ring]
      _ ≤ _ := mul_le_mul hGrow hg (Real.rpow_nonneg hN.le _) ha.le
  have htLo : N^d*η ≤ t := by
    calc
      _ = a*(N^(d-δ/2)*(N^(δ/2)*g)) := by
        rw [← mul_assoc (N^(d-δ/2)),← Real.rpow_add hN,sub_add_cancel]
        unfold η
        ring
      _ ≤ a*(a*s) := mul_le_mul_of_nonneg_left (mul_le_mul hAbsorb hsLo (by positivity) ha.le) ha.le
      _ = _ := by unfold t; ring
  have htHi : t ≤ N^(-d)*r^2 := by
    have hScale : a^2*(N^(-δ/2)*G^2) = N^(d-δ/2)*N^(-d)*(a*G)^2 := by
      rw [← Real.rpow_add hN,show d-δ/2+(-d) = -δ/2 by ring]
      ring
    calc
      _ ≤ a^2*(N^(-δ/2)*G^2) := mul_le_mul_of_nonneg_left hsHi (sq_nonneg a)
      _ = _ := hScale
      _ ≤ ((4*A)^2)⁻¹*N^(-d)*(a*G)^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGap
          (Real.rpow_nonneg hN.le _)) (sq_nonneg _)
      _ = _ := by unfold r; field_simp [hA₀.ne'] <;> ring
  have hηT : η ≤ t := (le_mul_of_one_le_left (mul_nonneg ha.le hg₀.le)
    (Real.one_le_rpow hN₁ hd.le)).trans htLo
  have htN : t ≤ N^(-d) := htHi.trans (mul_le_of_le_one_right (Real.rpow_nonneg hN.le _)
    (by nlinarith only [hrN.trans hdN,hr.le,mul_le_mul_of_nonneg_right (hrN.trans hdN) hr.le]))
  exact ⟨hr,hrN,hηLo,hηT.trans htN,htLo,htHi,ht₀,htN.trans hdN,(hηT.trans htN).trans hdN⟩

end LevyProbe
