module

public import Gaussian.GOEDecimationCountTransport
import Mathlib.Order.Interval.Finset.Fin

/-! Convert a centered count and a local interval count into order-statistic
localization for the central label cutoff in LSY v4, (7.30). -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

theorem coordinateCount_mono_set {n : ℕ} (x : Fin n → ℝ) {s t : Set ℝ} (h : s ⊆ t) :
    coordinateCount s x ≤ coordinateCount t x := by
  classical
  unfold coordinateCount
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩

theorem coordinateCount_union_le {n : ℕ} (x : Fin n → ℝ) (s t : Set ℝ) :
    coordinateCount (s ∪ t) x ≤ coordinateCount s x + coordinateCount t x := by
  classical
  simp only [coordinateCount_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : x i ∈ s <;> by_cases ht : x i ∈ t <;> simp [hs, ht]

/-- Every rank at or before an eigenvalue below a cutoff contributes to the
closed half-line count at that cutoff. -/
theorem rank_succ_le_coordinateCount_Iic_of_le {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {i : Fin n} {r : ℝ} (hi : x i ≤ r) : i.val + 1 ≤ coordinateCount (Iic r) x := by
  classical
  have hSub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => x j ∈ Iic r) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx (Finset.mem_Iic.mp hj)).trans hi⟩
  have h := Finset.card_le_card hSub
  rwa [Fin.card_Iic] at h

/-- Once an eigenvalue reaches a cutoff from below, at most its rank many
eigenvalues are strictly below that cutoff. -/
theorem coordinateCount_Iio_le_rank_of_le {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {i : Fin n} {r : ℝ} (hi : r ≤ x i) : coordinateCount (Iio r) x ≤ i.val := by
  classical
  have hSub : Finset.univ.filter (fun j : Fin n => x j ∈ Iio r) ⊆ Finset.Iio i := by
    intro j hj
    apply Finset.mem_Iio.mpr
    by_contra! hn
    exact (not_lt_of_ge (hi.trans (hx hn))) (Finset.mem_filter.mp hj).2
  have h := Finset.card_le_card hSub
  rwa [Fin.card_Iio] at h

/-- `universalityperturbation2`: if the count below zero is centered and
the central interval contains few eigenvalues, each label outside the
enlarged central window lies outside that interval. -/
theorem radius_lt_abs_coordinate_of_outside_central_labels {n : ℕ} {x : Fin n → ℝ}
    (hx : Monotone x) {r : ℝ} (hr : 0 ≤ r) {c d m : ℕ}
    (hZero₁ : c ≤ coordinateCount (Iio 0) x + d)
    (hZero₂ : coordinateCount (Iio 0) x ≤ c + d)
    (hLocal : coordinateCount (Icc (-r) r) x ≤ m) {i : Fin n}
    (hi : i.val + (d + m) < c ∨ c + (d + m) < i.val) :
    r < |x i| := by
  have hCut₁ : coordinateCount (Iio 0) x ≤
      coordinateCount (Iio (-r)) x + coordinateCount (Icc (-r) r) x := by
    refine (coordinateCount_mono_set x (t := Iio (-r) ∪ Icc (-r) r) ?_).trans
      (coordinateCount_union_le x _ _)
    intro z hz
    by_cases h : z < -r
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt h, (show z < 0 from hz).le.trans hr⟩
  have hCut₂ : coordinateCount (Iic r) x ≤
      coordinateCount (Iio 0) x + coordinateCount (Icc (-r) r) x := by
    refine (coordinateCount_mono_set x (t := Iio 0 ∪ Icc (-r) r) ?_).trans
      (coordinateCount_union_le x _ _)
    intro z hz
    by_cases h : z < 0
    · exact Or.inl h
    · exact Or.inr ⟨(neg_nonpos.mpr hr).trans (le_of_not_gt h), hz⟩
  rcases hi with hLower | hUpper
  · have h : x i < -r := by
      by_contra! hn
      have hCount := coordinateCount_Iio_le_rank_of_le hx hn
      omega
    exact (by linarith only [h] : r < -x i).trans_le (neg_le_abs _)
  · have h : r < x i := by
      by_contra! hn
      have hCount := rank_succ_le_coordinateCount_Iic_of_le hx hn
      omega
    exact h.trans_le (le_abs_self _)

/-- A discarded label forces the first coordinate of any relatively close
ordered tuple away from the translated test center. -/
theorem radius_sub_relativeBound_sub_shift_lt_abs_first {n k : ℕ} (x : Fin n → ℝ)
    (ρ : Fin (k + 1) ↪ Fin n) (A : Finset (Fin n)) {R L s : ℝ} (hL : 0 ≤ L)
    (hOutside : ∀ i ∉ A, R < |x i|) (hρ : ¬∀ i, ρ i ∈ A)
    (hRel : ∀ i : Fin k, |x (ρ i.succ) - x (ρ 0)| ≤ L) :
    R - L - |s| < |x (ρ 0) + s| := by
  have hDist (i : Fin (k + 1)) : |x (ρ i) - x (ρ 0)| ≤ L := by
    refine Fin.cases ?_ hRel i
    simpa only [sub_self, abs_zero] using hL
  obtain ⟨i, hi⟩ := not_forall.mp hρ
  have h := hOutside (ρ i) hi
  have hTriangle : |x (ρ i)| ≤ |x (ρ i) - x (ρ 0)| + |x (ρ 0) + s| + |s| := by
    calc
      _ = |(x (ρ i) - x (ρ 0) + (x (ρ 0) + s)) - s| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [h, hTriangle, hDist i]

/-- `universalityperturbation2`: deterministic loss of a central-label
restriction for a test with bounded relative support and a polynomial
first-coordinate tail. This has the full ordered-distinct multiplicity. -/
theorem norm_relativeFactorialSum_sub_central_labels_le {n k : ℕ} (x : Fin n → ℝ)
    (A : Finset (Fin n)) (F : ℝ → (Fin k → ℝ) → ℂ) (m : ℕ) {R L s T C : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C) (hRadius : T ≤ R - L - |s|)
    (hOutside : ∀ i ∉ A, R < |x i|)
    (hRel : ∀ a w, (¬∀ i : Fin k, |w i| ≤ L) → F a w = 0)
    (hTail : ∀ a w, (1 + |a| ^ m) * ‖F a w‖ ≤ C) :
    let term (ρ : Fin (k + 1) ↪ Fin n) := F (x (ρ 0) + s) (fun i => x (ρ i.succ) - x (ρ 0))
    ‖(∑ ρ, term ρ) - ∑ ρ ∈ Finset.univ.filter (fun ρ => ∀ i, ρ i ∈ A), term ρ‖ ≤
      (n : ℝ) ^ (k + 1) * (C / (1 + T ^ m)) := by
  classical
  intro term
  let P (ρ : Fin (k + 1) ↪ Fin n) := ∀ i, ρ i ∈ A
  let J := Finset.univ.filter (fun ρ => ¬P ρ)
  have hPoint (ρ : Fin (k + 1) ↪ Fin n) (hρ : ¬P ρ) : ‖term ρ‖ ≤ C / (1 + T ^ m) := by
    let w (i : Fin k) := x (ρ i.succ) - x (ρ 0)
    by_cases hW : ∀ i : Fin k, |w i| ≤ L
    · have hRadius' : T ≤ |x (ρ 0) + s| := hRadius.trans
        (radius_sub_relativeBound_sub_shift_lt_abs_first x ρ A hL hOutside hρ hW).le
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ hT hRadius' m))
        (norm_nonneg _)).trans (hTail _ _)
    · change ‖F (x (ρ 0) + s) w‖ ≤ _
      rw [hRel _ _ hW, norm_zero]
      positivity
  have hSplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k + 1) ↪ Fin n)) P term
  change ‖(∑ ρ, term ρ) - ∑ ρ ∈ Finset.univ.filter P, term ρ‖ ≤ _
  rw [← hSplit, add_sub_cancel_left]
  have hJ : J.card ≤ n ^ (k + 1) := by
    have h := Fintype.card_le_of_injective (fun ρ : Fin (k + 1) ↪ Fin n => (ρ : Fin (k + 1) → Fin n))
      Function.Embedding.coe_injective
    exact (Finset.card_le_univ J).trans (by simpa using h)
  calc
    _ ≤ ∑ ρ ∈ J, ‖term ρ‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ J, C / (1 + T ^ m) := Finset.sum_le_sum (fun ρ hρ => hPoint ρ (Finset.mem_filter.mp hρ).2)
    _ = (J.card : ℝ) * (C / (1 + T ^ m)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)

end LevyProbe
