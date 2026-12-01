module

public import Gaussian.ShortRangeExteriorForceDerivative

/-! Only the omitted gaps enter bounds for the shortened exterior force. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace LevyProbe

private theorem abs_inv_sub_inv_le_of_abs_lower {a b δ : ℝ} (hδ : 0 < δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    |a⁻¹-b⁻¹| ≤ (δ*δ)⁻¹*|a-b| := by
  have ha' : a ≠ 0 := abs_pos.1 (hδ.trans_le ha)
  have hb' : b ≠ 0 := abs_pos.1 (hδ.trans_le hb)
  have hEq : a⁻¹-b⁻¹ = (b-a)*(a*b)⁻¹ := by
    field_simp
  have hLe : δ*δ ≤ |a| * |b| := mul_le_mul ha hb hδ.le (abs_nonneg _)
  rw [hEq,abs_mul,abs_inv,abs_mul,abs_sub_comm b a,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (mul_pos (hδ.trans_le ha) (hδ.trans_le hb)) (mul_pos hδ hδ)).2 hLe)
    (abs_nonneg _)

/-- A lower bound for the omitted gaps controls the change in exterior force.
No lower bound on the retained neighbor gaps enters this estimate. -/
theorem norm_shortRangeExteriorForcePath_sub_le {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ)
    {Z W : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t))
    (hW : ∀ t, Function.Injective (W t))
    (hZG : ∀ t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |Z t i-Z t j|)
    (hWG : ∀ t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |W t i-W t j|)
    (m c : C(Icc (0:ℝ) T,ℝ)) :
    ‖shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J ext N W c‖ ≤
      (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖Z-W‖+‖m-c‖ := by
  let K := 2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBound : 0 ≤ K*‖Z-W‖+‖m-c‖ :=
    add_nonneg (mul_nonneg hK (norm_nonneg _)) (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hBound).2
  intro t
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro i
  rw [Real.norm_eq_abs]
  change |shortRangeExteriorForcePath J ext N Z m t i-shortRangeExteriorForcePath J ext N W c t i| ≤ _
  rw [shortRangeExteriorForcePath_eval_of_simple J ext N hZ m,
    shortRangeExteriorForcePath_eval_of_simple J ext N hW c]
  by_cases hi : i ∈ ext
  · simp only [ite_eq_left hi]
    let L := Finset.univ \ J i
    let d (j : Fin n) := (Z t i-Z t j)⁻¹-(W t i-W t j)⁻¹
    let M := (δ*δ)⁻¹*(2*‖Z-W‖)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hGap (j : Fin n) (hj : j ∈ L) : |d j| ≤ M := by
      by_cases hji : j=i
      · subst j
        simpa only [d,sub_self,inv_zero,abs_zero] using hM
      · refine (abs_inv_sub_inv_le_of_abs_lower hδ (hZG t i hi j hj hji)
          (hWG t i hi j hj hji)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hEq : (Z t i-Z t j)-(W t i-W t j) = (Z-W) t i-(Z-W) t j := by
          change _ = (Z t i-W t i)-(Z t j-W t j)
          ring
        rw [hEq]
        have hNorm (k : Fin n) : |(Z-W) t k| ≤ ‖Z-W‖ :=
          (norm_le_pi_norm ((Z-W) t) k).trans (ContinuousMap.norm_coe_le_norm (Z-W) t)
        exact (abs_sub _ _).trans (by simpa only [two_mul] using add_le_add (hNorm i) (hNorm j))
    have hSum : |∑ j ∈ L, d j| ≤ (n:ℝ)*M := calc
      _ ≤ ∑ j ∈ L, |d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ L, M := Finset.sum_le_sum hGap
      _ = (L.card:ℝ)*M := by simp
      _ ≤ (n:ℝ)*M := mul_le_mul_of_nonneg_right (by
        exact_mod_cast (show L.card ≤ n by simpa only [Fintype.card_fin] using Finset.card_le_univ L)) hM
    have hCenter : |m t-c t| ≤ ‖m-c‖ := ContinuousMap.norm_coe_le_norm (m-c) t
    have hEq :
        (N⁻¹*(∑ j ∈ L, (Z t i-Z t j)⁻¹)+m t) -
          (N⁻¹*(∑ j ∈ L, (W t i-W t j)⁻¹)+c t) =
          N⁻¹*(∑ j ∈ L, d j)+(m t-c t) := by
      rw [show (∑ j ∈ L, d j) = (∑ j ∈ L, (Z t i-Z t j)⁻¹) - ∑ j ∈ L, (W t i-W t j)⁻¹
        from Finset.sum_sub_distrib _ _]
      ring
    rw [hEq]
    calc
      _ ≤ |N⁻¹*(∑ j ∈ L, d j)|+|m t-c t| := abs_add_le ..
      _ ≤ N⁻¹*((n:ℝ)*M)+‖m-c‖ := by
        rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hN)]
        exact add_le_add (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hN)) hCenter
      _ = _ := by dsimp [K,M]; ring
  · simpa only [ite_eq_right hi,sub_self,abs_zero] using hBound

/-- Uniform omitted-gap separation turns compact path Lipschitz bounds for the full flow
and centering rate into the external-force bound required for shortened continuation. -/
theorem lipschitzWith_shortRangeExteriorForcePath {n : ℕ} {T : ℝ} {A : Type*} [MetricSpace A]
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ)
    {Z : A → DysonWindowPath n T} {m : A → C(Icc (0:ℝ) T,ℝ)} {LZ Lm : ℝ≥0}
    (hZ : LipschitzWith LZ Z) (hm : LipschitzWith Lm m) (hSimple : ∀ a t, Function.Injective (Z a t))
    (hGap : ∀ a t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |Z a t i-Z a t j|) :
    LipschitzWith ⟨(2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*LZ+Lm,by positivity⟩
      (fun a => shortRangeExteriorForcePath J ext N (Z a) (m a)) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro a b
  rw [dist_eq_norm]
  have h := norm_shortRangeExteriorForcePath_sub_le J ext hN hδ
    (hSimple a) (hSimple b) (hGap a) (hGap b) (m a) (m b)
  have hz := hZ.dist_le_mul a b
  have hc := hm.dist_le_mul a b
  rw [dist_eq_norm] at hz hc
  refine h.trans ?_
  calc
    _ ≤ (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*(LZ*dist a b)+Lm*dist a b :=
      add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) hc
    _ = _ := by change _ = ((2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*(LZ:ℝ)+Lm)*dist a b; ring

end LevyProbe
