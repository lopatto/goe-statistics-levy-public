module

public import Gaussian.GOEComplexFactorial
public import Gaussian.GOEPhysicalCutoff

/-! The spatial cutoff extends the all-size Hermite translation estimate
from a compact test to the Fourier band in LSY v4, (7.29). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private theorem card_factorialTuples_le {n k : ℕ} (J : Finset (Fin k ↪ Fin n)) : J.card ≤ n ^ k := by
  have h := Fintype.card_le_of_injective (fun j : Fin k ↪ Fin n => (j : Fin k → Fin n))
    Function.Embedding.coe_injective
  exact (Finset.card_le_univ J).trans (by simpa using h)

/-- Taking expectations of the pointwise cutoff tail loses only the number of marked tuples. -/
theorem norm_goeUnfoldedFactorialExpectation_sub_physicalCutoff_le {n k : ℕ} {R : ℝ} (hR : 0 < R)
    (J : Finset (Fin (k + 1) ↪ Fin n)) {F : ℝ × (Fin k → ℝ) → ℂ} (hF : Continuous F)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hD : ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C) (s : ℝ) :
    ‖goeUnfoldedFactorialExpectation J (F ∘ factorialRelativeCoordinates k) s -
      goeUnfoldedFactorialExpectation J (goeRelativePhysicalCutoff R F) s‖ ≤
      (n : ℝ) ^ (k + 1) * (C / (1 + R ^ m)) := by
  let G := F ∘ factorialRelativeCoordinates k
  let H := goeRelativePhysicalCutoff R F
  let f := goeUnfoldedFactorialSum J G s
  let g := goeUnfoldedFactorialSum J H s
  have hG : Continuous G := hF.comp (factorialRelativeCoordinates k).continuous
  have hH : Continuous H := continuous_goeRelativePhysicalCutoff R hF
  have hB (v : Fin (k + 1) → ℝ) : ‖G v‖ ≤ C := by
    have h := hD (factorialRelativeCoordinates k v).1 (factorialRelativeCoordinates k v).2
    change (1 + |(factorialRelativeCoordinates k v).1| ^ m) * ‖G v‖ ≤ C at h
    exact (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))).trans h
  have hBH (v : Fin (k + 1) → ℝ) : ‖H v‖ ≤ C := by
    change ‖goePhysicalAxisCutoff R (v 0) • G v‖ ≤ C
    rw [norm_smul, Real.norm_of_nonneg (goePhysicalAxisCutoff_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (goePhysicalAxisCutoff_le_one _ _)).trans (hB v)
  have hIntF := integrable_goeUnfoldedFactorialSum J hG.measurable hB s
  have hIntG := integrable_goeUnfoldedFactorialSum J hH.measurable hBH s
  let M := (n : ℝ) ^ (k + 1) * (C / (1 + R ^ m))
  have hPoint (x : UpperEntries n) : ‖f x - g x‖ ≤ M := by
    let v (ρ : Fin (k + 1) ↪ Fin n) (i : Fin (k + 1)) := goeAscendingUnfoldedTuple x (ρ i) + s
    change ‖(∑ ρ ∈ J, G (v ρ)) - (∑ ρ ∈ J, H (v ρ))‖ ≤ M
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ ρ ∈ J, ‖G (v ρ) - H (v ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ _ρ ∈ J, C / (1 + R ^ m) := Finset.sum_le_sum fun ρ _ =>
        norm_comp_factorialRelativeCoordinates_sub_physicalCutoff_le hR F m hC hD (v ρ)
      _ = (J.card : ℝ) * (C / (1 + R ^ m)) := by simp
      _ ≤ M := mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorialTuples_le J) (by positivity)
  change ‖(∫ x, f x ∂goe n) - ∫ x, g x ∂goe n‖ ≤ M
  rw [← integral_sub hIntF hIntG]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (hIntF.sub hIntG).norm (integrable_const M) hPoint).trans_eq (by simp))

private theorem support_goeRelativePhysicalCutoff_box {k : ℕ} {R L : ℝ} (hR : 0 < R)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {F : ℝ × (Fin k → ℝ) → ℂ}
    (hZero : ∀ a w, w ∉ K → F (a, w) = 0)
    (hL : 0 ≤ L) (hDom : ∀ w ∈ K, ∀ i : Fin k, |w i| ≤ L) {v : Fin (k + 1) → ℝ}
    (hv : v ∈ tsupport (goeRelativePhysicalCutoff R F)) :
    |v 0| ≤ 2 * R ∧ ∀ i : Fin (k + 1), |v i - v 0| ≤ L := by
  let E := factorialRelativeCoordinates k
  have hClosed : IsClosed (E ⁻¹' (Icc (-(2 * R)) (2 * R) ×ˢ K)) :=
    (isClosed_Icc.prod hK.isClosed).preimage E.continuous
  have hSub : Function.support (goeRelativePhysicalCutoff R F) ⊆
      E ⁻¹' (Icc (-(2 * R)) (2 * R) ×ˢ K) := by
    intro x hx
    have hA : |x 0| ≤ 2 * R := by
      by_contra! h
      exact hx (show goeRelativePhysicalCutoff R F x = 0 by
        simp [goeRelativePhysicalCutoff, goePhysicalAxisCutoff_eq_zero hR h.le])
    have hW : (E x).2 ∈ K := by
      by_contra h
      apply hx
      change goePhysicalAxisCutoff R (x 0) • F (E x) = 0
      rw [show E x = ((E x).1, (E x).2) from rfl, hZero _ _ h, smul_zero]
    exact ⟨abs_le.mp hA, hW⟩
  have hp := closure_minimal hSub hClosed hv
  refine ⟨abs_le.mpr hp.1, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => hDom _ hp.2 j) i
  simpa only [sub_self, abs_zero] using hL

private theorem sqrt_natCast_eq_quarter_mul {n : ℕ} (hn : 0 < (n : ℝ)) :
    Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
  norm_num

private theorem sqrt_hermite_rate_le {n : ℕ} (hn : 0 < (n : ℝ)) {a b C : ℝ}
    (hC : 0 ≤ C) (hLen : b - a ≤ 4 * Real.sqrt n) :
    Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) ≤
      Real.sqrt (5 * C) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn
  have hFrac : (b - a) / n ≤ 4 / Real.sqrt n := by
    refine (div_le_div_of_nonneg_right hLen hn.le).trans_eq ?_
    calc
      _ = (4 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ)) ^ 2 :=
        congrArg (fun x : ℝ => (4 * Real.sqrt (n : ℝ)) / x) (Real.sq_sqrt hn.le).symm
      _ = _ := by field_simp [hS.ne']
  calc
    _ ≤ Real.sqrt (C * (5 / Real.sqrt n)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ hC
      exact (add_le_add le_rfl hFrac).trans_eq (by ring)
    _ = _ := by
      have hInv : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hn.le, Real.sqrt_eq_rpow]
      have hInside : C * (5 / Real.sqrt n) = (5 * C) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← hInv]
        ring
      rw [hInside, Real.sqrt_mul (by positivity : 0 ≤ 5 * C)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
      norm_num

/-- The full ordered-distinct GOE expectation of a rapidly decaying relative
coordinate test changes by order `n^(-1/4)` for the shifts in LSY (7.29). -/
theorem exists_eventually_norm_goeUnfoldedFactorialExpectation_shift_add_sub_le {k : ℕ}
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    (hDom : ∀ w ∈ K, ∀ i : Fin k, |w i| ≤ L)
    {F : ℝ × (Fin k → ℝ) → ℂ} (hF : Continuous F) (hZero : ∀ a w, w ∉ K → F (a, w) = 0)
    (hTail : ∀ m : ℕ, ∃ C ≥ 0, ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s h : ℝ, |s| ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      |h| ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      let G := F ∘ factorialRelativeCoordinates k
      ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ G (s + h) -
        goeUnfoldedFactorialExpectation (n := n) Finset.univ G s‖ ≤ B * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hTranslate⟩ := exists_norm_goeUnfoldedFactorialExpectation_translate_sub_le
    (Nat.succ_pos k) (show 0 ≤ 2 * L by positivity)
  let m := 4 * (k + 1) + 1
  obtain ⟨A, hA, hTailA⟩ := hTail m
  obtain ⟨D, _, hTailD⟩ := hTail 2
  let G := F ∘ factorialRelativeCoordinates k
  let M := ∫ v, ‖G v‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hG : Integrable G := integrable_comp_factorialRelativeCoordinates_of_decay hK hF hZero hTailD
  refine ⟨2 * A + 2 * Real.sqrt (5 * C) * M, by positivity, ?_⟩
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge := ((tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp hNat).eventually_ge_atTop
    (2 * Real.pi * (4 + L))
  filter_upwards [eventually_ge_atTop (k + 1), hLarge] with n hn hBig
  intro s h hs hh
  let R := (n : ℝ) ^ (1 / 4 : ℝ)
  let ε := (n : ℝ) ^ (-(1 / 4 : ℝ))
  let a := -max s (s + h)
  let b := -min s (s + h)
  let H := goeRelativePhysicalCutoff R F
  let J : Finset (Fin (k + 1) ↪ Fin n) := Finset.univ
  let e (G' : (Fin (k + 1) → ℝ) → ℂ) (t : ℝ) := goeUnfoldedFactorialExpectation J G' t
  have hn' : 0 < n := (Nat.succ_pos k).trans_le hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have hNR₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hR : 0 < R := Real.rpow_pos_of_pos hnR _
  have hR₁ : 1 ≤ R := Real.one_le_rpow hNR₁ (by norm_num)
  have hρ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hρR : Real.sqrt (n : ℝ) = R * R := sqrt_natCast_eq_quarter_mul hnR
  have hRS : R ≤ Real.sqrt n := by
    rw [hρR]
    exact le_mul_of_one_le_right hR.le hR₁
  change 2 * Real.pi * (4 + L) ≤ R at hBig
  have hHSupp : HasCompactSupport H := hasCompactSupport_goeRelativePhysicalCutoff hR hK hZero
  have hH : Continuous H := continuous_goeRelativePhysicalCutoff R hF
  have hL1 : (∫ v, ‖H v‖) ≤ M := by
    apply integral_mono (hH.norm.integrable_of_hasCompactSupport hHSupp.norm) hG.norm
    intro v
    change ‖goePhysicalAxisCutoff R (v 0) • G v‖ ≤ ‖G v‖
    rw [norm_smul, Real.norm_of_nonneg (goePhysicalAxisCutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (goePhysicalAxisCutoff_le_one _ _)
  have hab : a ≤ b := neg_le_neg (min_le_max ..)
  have hSum : |s + h| ≤ 2 * R := by
    exact (abs_add_le _ _).trans ((add_le_add hs hh).trans_eq (by ring))
  have hs' : |s| ≤ 2 * R := hs.trans (by linarith only [hR])
  have ha : -(2 * R) ≤ a := by
    dsimp [a]
    exact neg_le_neg (max_le ((abs_le.mp hs').2) ((abs_le.mp hSum).2))
  have hb : b ≤ 2 * R := by
    unfold b
    exact neg_le.mp (le_min ((abs_le.mp hs').1) ((abs_le.mp hSum).1))
  have hLen : b - a ≤ 4 * Real.sqrt n := by linarith only [ha, hb, hRS]
  have hStrip : (Real.pi / Real.sqrt (n : ℝ)) * (4 * R + L) ≤ 1 / 2 := by
    have hLin : 4 * R + L ≤ (4 + L) * R := by
      nlinarith only [mul_le_mul_of_nonneg_left hR₁ hL]
    have hQuad := mul_le_mul_of_nonneg_right hBig hR.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ, hρR]
    nlinarith only [mul_le_mul_of_nonneg_left hLin Real.pi_pos.le, hQuad]
  have hGeometry (v : Fin (k + 1) → ℝ) (hv : v ∈ tsupport H) :
      (∀ i j : Fin (k + 1), |v i - v j| ≤ 2 * L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2 := by
    obtain ⟨hV, hDiff⟩ := support_goeRelativePhysicalCutoff_box hR hK hZero hL hDom hv
    constructor
    · intro i j
      calc
        _ = |(v i - v 0) - (v j - v 0)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans ((add_le_add (hDiff i) (hDiff j)).trans_eq (by ring))
    · intro i t ht
      have ht' : |t| ≤ 2 * R := abs_le.mpr ⟨ha.trans ht.1, ht.2.trans hb⟩
      have hBound : |v i + t| ≤ 4 * R + L := by
        calc
          _ = |(v i - v 0) + v 0 + t| := by congr 1; ring
          _ ≤ |(v i - v 0) + v 0| + |t| := abs_add_le _ _
          _ ≤ (|v i - v 0| + |v 0|) + |t| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ _ := by linarith only [hDiff i, hV, ht']
      have hd := goeHermiteMicroscopicScale_pos hn'
      have hd' : goeHermiteMicroscopicScale n ≤ Real.pi / Real.sqrt (n : ℝ) :=
        (le_div_iff₀ hρ).mpr (goeHermiteMicroscopicScale_mul_sqrt_le hn')
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul hd' hBound (abs_nonneg _) (by positivity)).trans hStrip
  have hOrder : ‖e H (s + h) - e H s‖ = ‖e H (-b) - e H (-a)‖ := by
    unfold a b
    by_cases hSh : s ≤ s + h
    · rw [min_eq_left hSh, max_eq_right hSh, neg_neg, neg_neg, norm_sub_rev]
    · have hSh' := le_of_not_ge hSh
      rw [min_eq_right hSh', max_eq_left hSh', neg_neg, neg_neg]
  have hChange : ‖e H (s + h) - e H s‖ ≤ 2 * Real.sqrt (5 * C) * M * ε := by
    rw [hOrder]
    refine (hTranslate hn hab H hH hHSupp hGeometry).trans ?_
    have hRate := sqrt_hermite_rate_le hnR hC hLen
    have hL1₀ : 0 ≤ ∫ v, ‖H v‖ := integral_nonneg fun _ => norm_nonneg _
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hRate (by norm_num)) hL1 hL1₀
      (by positivity)).trans_eq ?_
    unfold ε
    ring
  have hTailBound (t : ℝ) : ‖e G t - e H t‖ ≤ A * ε := by
    refine (norm_goeUnfoldedFactorialExpectation_sub_physicalCutoff_le hR J hF m hA hTailA t).trans ?_
    have hPower : R ^ m = (n : ℝ) ^ ((k + 1 : ℕ) + (1 / 4 : ℝ)) := by
      unfold R
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      unfold m
      push_cast
      ring
    calc
      _ ≤ (n : ℝ) ^ (k + 1) * (A / R ^ m) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hA (pow_pos hR _) (by linarith)) (by positivity)
      _ = A * ((n : ℝ) ^ (k + 1) / R ^ m) := by ring
      _ = _ := by
        rw [hPower, ← Real.rpow_natCast (n : ℝ) (k + 1), ← Real.rpow_sub hnR]
        rw [show ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) + (1 / 4 : ℝ)) = -(1 / 4 : ℝ) by ring]
  change ‖e G (s + h) - e G s‖ ≤ (2 * A + 2 * Real.sqrt (5 * C) * M) * ε
  have hEq : e G (s + h) - e G s =
      ((e G (s + h) - e H (s + h)) + (e H (s + h) - e H s)) + (e H s - e G s) := by ring
  rw [hEq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_sub_rev (e H s) (e G s)]
  have hTotal := add_le_add (add_le_add (hTailBound (s + h)) hChange) (hTailBound s)
  exact hTotal.trans_eq (by ring)

end LevyProbe
