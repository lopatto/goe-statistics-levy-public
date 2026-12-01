module

public import Gaussian.GOEComplexFactorial
public import Gaussian.GOEPhysicalCutoff

/-! The central-label replacement for the rapidly decaying first-coordinate
GOE factorial tests in LSY v4, (7.30). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- Ordered distinct tuples using only the central labels within a given width. -/
def goeCentralLabelTuples (n k width : ℕ) : Finset (Fin (k + 1) ↪ Fin n) :=
  Finset.univ.filter fun ρ => ∀ i : Fin (k + 1), n / 2 ≤ (ρ i).val + width ∧ (ρ i).val ≤ n / 2 + width

private theorem goeCentralLabelTuples_eq_filter_indices (n k width : ℕ) :
    goeCentralLabelTuples n k width = Finset.univ.filter (fun ρ => ∀ i,
      ρ i ∈ (Finset.univ : Finset (Fin n)).filter fun j => n / 2 ≤ j.val + width ∧ j.val ≤ n / 2 + width) := by
  ext r
  simp [goeCentralLabelTuples]

private theorem card_labelTuples_le {n k : ℕ} (J : Finset (Fin k ↪ Fin n)) : J.card ≤ n ^ k := by
  have h := Fintype.card_le_of_injective (fun j : Fin k ↪ Fin n => (j : Fin k → Fin n))
    Function.Embedding.coe_injective
  exact (Finset.card_le_univ J).trans (by simpa using h)

private theorem norm_goeUnfoldedFactorialSum_sub_filter_le {n k : ℕ} (P : (Fin k ↪ Fin n) → Prop)
    [DecidablePred P] {F : (Fin k → ℝ) → ℂ} {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B)
    (s : ℝ) (x : UpperEntries n) :
    ‖goeUnfoldedFactorialSum Finset.univ F s x -
      goeUnfoldedFactorialSum (Finset.univ.filter P) F s x‖ ≤ (n : ℝ) ^ k * B := by
  let f (ρ : Fin k ↪ Fin n) := F (fun i => goeAscendingUnfoldedTuple x (ρ i) + s)
  let J := Finset.univ.filter (fun ρ => ¬ P ρ)
  have hSplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k ↪ Fin n)) P f
  have hJ : (J.card : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast card_labelTuples_le J
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  change ‖(∑ ρ, f ρ) - ∑ ρ ∈ Finset.univ.filter P, f ρ‖ ≤ _
  rw [← hSplit, add_sub_cancel_left]
  calc
    _ ≤ ∑ ρ ∈ J, ‖f ρ‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ J, B := Finset.sum_le_sum fun ρ _ => hB _
    _ = (J.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hB₀

/-- A good-window pointwise bound and a uniform exceptional bound give an
expectation error controlled by the central label failure probability. -/
theorem norm_goeUnfoldedFactorialExpectation_sub_centralLabels_le {n k width m : ℕ}
    {L r s T C B : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hRadius : T ≤ r - L - |s|) {F : ℝ × (Fin k → ℝ) → ℂ} (hF : Measurable F)
    (hB : ∀ a w, ‖F (a, w)‖ ≤ B)
    (hRel : ∀ a w, (¬∀ i : Fin k, |w i| ≤ L) → F (a, w) = 0)
    (hTail : ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C) :
    let G := F ∘ factorialRelativeCoordinates k
    ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ G s -
      goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k width) G s‖ ≤
      (n : ℝ) ^ (k + 1) * (C / (1 + T ^ m)) + (n : ℝ) ^ (k + 1) * B *
        (goe n).real (goeAscendingUnfoldedTuple ⁻¹' (goeCentralLabelFailure n (n / 2) width r)) := by
  classical
  intro G
  let J := goeCentralLabelTuples n k width
  let μ := goe n
  let A := (Finset.univ : Finset (Fin n)).filter fun i => n / 2 ≤ i.val + width ∧ i.val ≤ n / 2 + width
  let S := goeAscendingUnfoldedTuple ⁻¹' goeCentralLabelFailure n (n / 2) width r
  let f := goeUnfoldedFactorialSum (n := n) Finset.univ G s
  let g := goeUnfoldedFactorialSum J G s
  let c := (n : ℝ) ^ (k + 1) * (C / (1 + T ^ m))
  let b := (n : ℝ) ^ (k + 1) * B
  have hc : 0 ≤ c := by unfold c; positivity
  have hGe : Measurable G := hF.comp (factorialRelativeCoordinates k).continuous.measurable
  have hG (v : Fin (k + 1) → ℝ) : ‖G v‖ ≤ B := hB _ _
  have hIntF := integrable_goeUnfoldedFactorialSum (n := n) Finset.univ hGe hG s
  have hIntG := integrable_goeUnfoldedFactorialSum J hGe hG s
  have hMeas : MeasurableSet S := measurable_goeAscendingUnfoldedTuple n
    (measurableSet_goeCentralLabelFailure n (n / 2) width r)
  have hPoint (x : UpperEntries n) : ‖f x - g x‖ ≤ c + S.indicator (fun _ => b) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (norm_goeUnfoldedFactorialSum_sub_filter_le _ hG s x).trans (le_add_of_nonneg_left hc)
    · rw [indicator_of_notMem hx, add_zero]
      have hOutside (i : Fin n) (hi : i ∉ A) : r < |goeAscendingUnfoldedTuple x i| := by
        apply lt_of_not_ge
        intro hxi
        apply hx
        have hOut : i.val + width < n / 2 ∨ n / 2 + width < i.val := by
          simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] using hi
        exact ⟨i, hOut, hxi⟩
      have h := norm_relativeFactorialSum_sub_central_labels_le (goeAscendingUnfoldedTuple x) A
        (fun a w => F (a, w)) m hL hT hC hRadius hOutside hRel hTail
      change ‖goeUnfoldedFactorialSum _ G s x - goeUnfoldedFactorialSum J G s x‖ ≤ c
      rw [show J = Finset.univ.filter (fun ρ => ∀ i, ρ i ∈ A) from
        goeCentralLabelTuples_eq_filter_indices n k width]
      simpa [goeUnfoldedFactorialSum, G, factorialRelativeCoordinates_apply, add_sub_add_right_eq_sub] using h
  have hIntS : Integrable (S.indicator fun _ => b) μ := (integrable_const _).indicator hMeas
  change ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ c + b * μ.real S
  rw [← integral_sub hIntF hIntG]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hIntF.sub hIntG).norm
    ((integrable_const c).add hIntS) hPoint).trans_eq ?_)
  change (∫ x, c + S.indicator (fun _ => b) x ∂μ) = _
  rw [integral_add (integrable_const c) hIntS, integral_indicator_const _ hMeas, smul_eq_mul]
  simp [μ, mul_comm b]

/-- Rapid spatial decay makes the full-to-central expected label replacement
smaller than any prescribed inverse power, uniformly over the LSY shift window. -/
theorem exists_eventually_norm_goeUnfoldedFactorialExpectation_sub_centralLabels_le {k : ℕ}
    {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hL : 0 ≤ L)
    {F : ℝ × (Fin k → ℝ) → ℂ} (hF : Continuous F)
    (hRel : ∀ a w, (¬∀ i : Fin k, |w i| ≤ L) → F (a, w) = 0)
    (hTail : ∀ m : ℕ, ∃ C ≥ 0, ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C)
    (D : ℝ) : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ 10 * (n : ℝ) ^ (δ / 2) →
      let G := F ∘ factorialRelativeCoordinates k
      ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ G s -
        goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊) G s‖ ≤
        B * (n : ℝ) ^ (-D) := by
  obtain ⟨c, hc, hP⟩ := exists_eventually_measureReal_goeUnfoldedCentralLabelFailure_le hδ hδ'
  obtain ⟨m, hm⟩ := exists_nat_ge ((D + (k + 1 : ℕ)) / δ)
  have hm' : D + (k + 1 : ℕ) ≤ δ * (m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hm
  obtain ⟨C, hC, hM⟩ := hTail m
  obtain ⟨A, hA, hA'⟩ := hTail 0
  have hBound (a : ℝ) (w : Fin k → ℝ) : ‖F (a, w)‖ ≤ A := by
    have h := hA' a w
    rw [pow_zero] at h
    linarith only [h, norm_nonneg (F (a, w))]
  let P := C / (c / 2) ^ m
  have hP₀ : 0 ≤ P := by unfold P; positivity
  refine ⟨P + A, add_nonneg hP₀ hA, ?_⟩
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge₁ := ((tendsto_rpow_atTop hδ).comp hNat).eventually_ge_atTop (4 * L / c)
  have hLarge₂ := ((tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).comp hNat).eventually_ge_atTop (40 / c)
  filter_upwards [hP (D + (k + 1 : ℕ)), eventually_gt_atTop (0 : ℕ), hLarge₁, hLarge₂] with n hFail hn h₁ h₂
  intro s hs
  let u := (n : ℝ) ^ δ
  let v := (n : ℝ) ^ (δ / 2)
  let r := c * u
  let T := (c / 2) * u
  let w := ⌊u⌋₊
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < u := Real.rpow_pos_of_pos hn' _
  have hv : 0 < v := Real.rpow_pos_of_pos hn' _
  have hT : 0 < T := by unfold T; positivity
  change 4 * L / c ≤ u at h₁
  change 40 / c ≤ v at h₂
  have hGeo₁ : L ≤ c * u / 4 := by nlinarith only [(div_le_iff₀ hc).mp h₁]
  have hGeo₂ : 10 * v ≤ c * u / 4 := by
    have hSq : v * v = u := by
      unfold u v
      rw [← Real.rpow_add hn', add_halves]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₂) hv.le
    nlinarith only [h, congrArg (c * ·) hSq]
  have hRadius : T ≤ r - L - |s| := by
    change |s| ≤ 10 * v at hs
    unfold T r
    linarith only [hGeo₁, hGeo₂, hs]
  have hPoint := norm_goeUnfoldedFactorialExpectation_sub_centralLabels_le (n := n) (width := w)
    hL hT.le hC hRadius hF.measurable hBound hRel hM
  refine hPoint.trans ?_
  have hDecay : (n : ℝ) ^ (k + 1) * (C / (1 + T ^ m)) ≤ P * (n : ℝ) ^ (-D) := by
    have hPower : T ^ m = (c / 2) ^ m * (n : ℝ) ^ (δ * (m : ℝ)) := by
      unfold T u
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul hn'.le]
    calc
      _ ≤ (n : ℝ) ^ (k + 1) * (C / T ^ m) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC (pow_pos hT _) (by linarith)) (by positivity)
      _ = P * ((n : ℝ) ^ (k + 1) / (n : ℝ) ^ (δ * (m : ℝ))) := by
        rw [hPower]
        unfold P
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hP₀
        rw [← Real.rpow_natCast, ← Real.rpow_sub hn']
        exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hm'])
  have hSmall : (n : ℝ) ^ (k + 1) * A *
      (goe n).real (goeAscendingUnfoldedTuple ⁻¹' goeCentralLabelFailure n (n / 2) w r) ≤
      A * (n : ℝ) ^ (-D) := by
    refine (mul_le_mul_of_nonneg_left hFail (by positivity)).trans_eq ?_
    calc
      _ = A * ((n : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(D + (k + 1 : ℕ)))) := by
        rw [Real.rpow_natCast]
        ring
      _ = _ := by rw [← Real.rpow_add hn', show ((k + 1 : ℕ) : ℝ) + -(D + (k + 1 : ℕ)) = -D by ring]
  rw [add_mul]
  exact add_le_add hDecay hSmall

end LevyProbe
