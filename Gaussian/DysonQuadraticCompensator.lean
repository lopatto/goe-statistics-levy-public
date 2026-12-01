module

public import Gaussian.MatrixBrownianQuadraticGrid
public import Gaussian.GOEMeasurableFrame

/-! Reciprocal-gap weights specialize the centered quadratic grid estimate to the real Dyson drift. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The other endpoint of an off-diagonal upper coordinate in row i. -/
def dysonRowPartner {n : ℕ} (i : Fin n) (q : UpperIndex n) : Fin n :=
  if q.val.1 = i then q.val.2 else q.val.1

/-- Bounded reciprocal-gap weights. A row contribution is retained when its absolute gap
is at least g. -/
def clippedDysonRowWeights {n : ℕ} (g : ℝ) (d : Fin n → ℝ) (i : Fin n) : UpperEntries n :=
  fun q => if (q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2 ∧
      g ≤ |d i - d (dysonRowPartner i q)| then (d i - d (dysonRowPartner i q))⁻¹ else 0

theorem abs_clippedDysonRowWeights_le {n : ℕ} {g : ℝ} (hg : 0 < g) (d : Fin n → ℝ)
    (i : Fin n) (q : UpperIndex n) : |clippedDysonRowWeights g d i q| ≤ g⁻¹ := by
  unfold clippedDysonRowWeights
  split_ifs with h
  · rw [abs_inv]
    exact inv_anti₀ hg h.2.2
  · exact abs_zero.trans_le (inv_nonneg.mpr hg.le)

theorem measurable_clippedDysonRowWeights {n : ℕ} {X : Type*} [MeasurableSpace X]
    {d : X → Fin n → ℝ} (hd : Measurable d) (g : ℝ) (i : Fin n) :
    Measurable (fun x => clippedDysonRowWeights g (d x) i) := by
  refine Measurable.of_eval fun q => ?_
  let gap (x : X) := d x i - d x (dysonRowPartner i q)
  have hGap : Measurable gap :=
    ((measurable_pi_apply i).comp hd).sub ((measurable_pi_apply _).comp hd)
  by_cases h : (q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2
  · have hF : Measurable (fun x => if g ≤ |gap x| then (gap x)⁻¹ else 0) :=
      hGap.inv.ite (measurableSet_le measurable_const hGap.abs) measurable_const
    have heq : (fun x => clippedDysonRowWeights g (d x) i q) =
        fun x => if g ≤ |gap x| then (gap x)⁻¹ else 0 := by
      funext x
      unfold clippedDysonRowWeights
      have hp : ((q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2 ∧
          g ≤ |d x i - d x (dysonRowPartner i q)|) ↔ g ≤ |gap x| :=
        ⟨fun he => he.2.2, fun he => ⟨h.1, h.2, he⟩⟩
      by_cases hx : g ≤ |gap x|
      · rw [ite_eq_left (hp.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (fun he => hx (hp.mp he)), ite_eq_right hx]
    rw [heq]
    exact hF
  · have heq : (fun x => clippedDysonRowWeights g (d x) i q) = fun _ => 0 := by
      funext x
      unfold clippedDysonRowWeights
      exact ite_eq_right fun he => h ⟨he.1, he.2.1⟩
    rw [heq]
    exact measurable_const

/-- If the gaps in row i exceed the cutoff, the centered weighted squares equal the quadratic
eigenvalue coefficient minus precisely the reciprocal-gap Dyson drift times the time step. -/
theorem weightedCenteredSquare_clippedDysonRowWeights {n : ℕ} {g : ℝ} (d : Fin n → ℝ)
    (i : Fin n) (w : UpperEntries n) (s : ℝ≥0)
    (hGap : ∀ j ≠ i, g ≤ |d i - d j|) :
    weightedCenteredSquare (upperGOEVariance s) (clippedDysonRowWeights g d i) w =
      (∑ j ∈ Finset.univ.erase i, (symmetricFill w i j)^2 / (d i - d j)) -
        (s : ℝ) * dysonRepulsion d i := by
  classical
  let P (q : UpperIndex n) := (q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2
  let Q := Finset.univ.filter P
  let f (j : Fin n) : UpperIndex n := ⟨(min i j, max i j), min_le_max⟩
  let φ (j : Fin n) := (d i - d j)⁻¹ * ((symmetricFill w i j)^2 - (s : ℝ) / (n : ℝ))
  let ψ (q : UpperIndex n) := (d i - d (dysonRowPartner i q))⁻¹ *
    (w q ^ 2 - (upperGOEVariance s q : ℝ))
  have hRow (q : UpperIndex n) (hq : P q) : dysonRowPartner i q ≠ i ∧ f (dysonRowPartner i q) = q := by
    rcases hq.1 with h | h
    · have hne : q.val.2 ≠ i := by
        intro he
        exact hq.2 (h.trans he.symm)
      have hPartner : dysonRowPartner i q = q.val.2 := ite_eq_left h
      rw [hPartner]
      refine ⟨hne, Subtype.ext ?_⟩
      change (min i q.val.2, max i q.val.2) = q.val
      rw [← h, min_eq_left q.property, max_eq_right q.property]
    · have hne : q.val.1 ≠ i := by
        intro he
        exact hq.2 (he.trans h.symm)
      have hPartner : dysonRowPartner i q = q.val.1 := ite_eq_right hne
      rw [hPartner]
      refine ⟨hne, Subtype.ext ?_⟩
      change (min i q.val.1, max i q.val.1) = q.val
      rw [← h, min_eq_right q.property, max_eq_left q.property]
  have hCol (j : Fin n) (hj : j ≠ i) : P (f j) ∧ dysonRowPartner i (f j) = j := by
    rcases lt_or_gt_of_ne hj with h | h
    · simp [P, f, dysonRowPartner, min_eq_right h.le, max_eq_left h.le, hj]
    · simp [P, f, dysonRowPartner, min_eq_left h.le, max_eq_right h.le, hj.symm]
  have hSum : (∑ j ∈ Finset.univ.erase i, φ j) = ∑ q ∈ Q, ψ q := by
    refine Finset.sum_nbij' f (dysonRowPartner i) ?_ ?_ ?_ ?_ ?_
    · exact fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hCol j (Finset.ne_of_mem_erase hj)).1⟩
    · exact fun q hq => Finset.mem_erase.2 ⟨(hRow q (Finset.mem_filter.1 hq).2).1, Finset.mem_univ _⟩
    · exact fun j hj => (hCol j (Finset.ne_of_mem_erase hj)).2
    · exact fun q hq => (hRow q (Finset.mem_filter.1 hq).2).2
    · intro j hj
      have h := hCol j (Finset.ne_of_mem_erase hj)
      have hne : (f j).val.1 ≠ (f j).val.2 := h.1.2
      simp only [φ, ψ, h.2, coe_upperGOEVariance, hne, ite_false, div_eq_mul_inv, one_mul]
      rfl
  calc
    _ = ∑ q ∈ Q, ψ q := by
      unfold weightedCenteredSquare Q
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : P q
      · have hg := hGap _ (hRow q hq).1
        have hPos : (q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2 ∧
            g ≤ |d i - d (dysonRowPartner i q)| := ⟨hq.1, hq.2, hg⟩
        rw [ite_eq_left hq]
        simp only [clippedDysonRowWeights, ite_eq_left hPos, ψ]
      · have hNeg : ¬((q.val.1 = i ∨ q.val.2 = i) ∧ q.val.1 ≠ q.val.2 ∧
            g ≤ |d i - d (dysonRowPartner i q)|) := fun he => hq ⟨he.1, he.2.1⟩
        rw [ite_eq_right hq]
        simp only [clippedDysonRowWeights, ite_eq_right hNeg, zero_mul]
    _ = ∑ j ∈ Finset.univ.erase i, φ j := hSum.symm
    _ = _ := by
      simp only [φ, mul_sub, Finset.sum_sub_distrib, dysonRepulsion]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv, mul_comm]
      · rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv, mul_comm]

end LevyProbe
