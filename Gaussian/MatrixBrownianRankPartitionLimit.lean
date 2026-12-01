module

public import Gaussian.MatrixBrownianGridRefinement
public import Gaussian.MatrixBrownianRankGridLimit
import Gaussian.MatrixBrownianLinearRefinement

/-! Positive-time rank observations are independent of the choice of vanishing mesh. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The accumulated rank observations on a deterministic grid prefix. -/
def matrixBrownianRankGridSum {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (m : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.range m, matrixBrownianRankIncrement B H₀ (t j) (t (j+1)) ω i

private theorem dist_left_le_dist_of_le {x y z : ℝ≥0} (hxy : x ≤ y) (hyz : y ≤ z) :
    dist x y ≤ dist x z := by
  simp only [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hxy)),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hxy.trans hyz))), neg_sub]
  exact sub_le_sub_right (NNReal.coe_le_coe.mpr hyz) _

/-- `universalityperturbation2`: sums on any two deterministic grid families with the same
endpoints and uniformly vanishing mesh have vanishing mean-square difference on a fixed
compact positive-time interval. -/
theorem tendsto_integral_sq_matrixBrownianRankGridSums_sub {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω v => B ij v ω) P)
    (x₀ : UpperEntries n) (i : Fin n) {a T : ℝ≥0} (ha : 0 < a)
    (t u : ℕ → ℕ → ℝ≥0) (m l : ℕ → ℕ) (ht : ∀ k, Monotone (t k)) (hu : ∀ k, Monotone (u k))
    (hFirst : ∀ k, t k 0 = u k 0) (hLast : ∀ k, t k (m k) = u k (l k))
    (hLower : ∀ k, a ≤ t k 0) (hUpper : ∀ k, t k (m k) ≤ T)
    (hMt : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ j < m k, dist (t k j) (t k (j+1)) < δ)
    (hMu : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ j < l k, dist (u k j) (u k (j+1)) < δ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    Tendsto (fun k => ∫ ω, (matrixBrownianRankGridSum B H₀ (t k) (m k) ω i -
      matrixBrownianRankGridSum B H₀ (u k) (l k) ω i)^2 ∂P) atTop (𝓝 0) := by
  intro H₀
  choose w p hw hEt hEu using fun k => exists_matrixBrownianGridRefinement (t k) (u k) (ht k) (hu k)
    (m k) (l k) (hFirst k) (hLast k)
  let Et (k : ℕ) := (hEt k).some
  let Eu (k : ℕ) := (hEu k).some
  let r (k j : ℕ) := t k ((Et k).parent j)
  let s (k j : ℕ) := u k ((Eu k).parent j)
  have hr (k j : ℕ) : r k j ≤ w k j := (Et k).time_parent_le (hw k) j
  have hs (k j : ℕ) : s k j ≤ w k j := (Eu k).time_parent_le (hw k) j
  have hEnd (k : ℕ) : w k (p k) ≤ T := by
    rw [← (Et k).last, (Et k).time_eq _ le_rfl]
    exact hUpper k
  have hLow (k j : ℕ) (_hj : j < p k) : a ≤ r k j ∧ a ≤ s k j := by
    exact ⟨(hLower k).trans (ht k (Nat.zero_le _)),
      ((hLower k).trans_eq (hFirst k)).trans (hu k (Nat.zero_le _))⟩
  have hClose (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ j < p k, dist (r k j) (s k j) < δ := by
    filter_upwards [hMt (δ/2) (by positivity), hMu (δ/2) (by positivity)] with k htk huk
    intro j hj
    have h1 : dist (r k j) (w k j) < δ/2 :=
      (dist_left_le_dist_of_le (hr k j) ((Et k).time_le_parent_succ (hw k) hj)).trans_lt
        (htk _ ((Et k).parent_spec hj).1)
    have h2 : dist (s k j) (w k j) < δ/2 :=
      (dist_left_le_dist_of_le (hs k j) ((Eu k).time_le_parent_succ (hw k) hj)).trans_lt
        (huk _ ((Eu k).parent_spec hj).1)
    have hd := dist_triangle_right (r k j) (s k j) (w k j)
    linarith
  have hLimit := tendsto_integral_sq_matrixBrownianRankGridDifference_zero hB hInd x₀ i ha w r s p
    hw hEnd hr hs hLow hClose
  apply hLimit.congr'
  refine Eventually.of_forall fun k => integral_congr_ae (ae_of_all _ fun ω => ?_)
  change (∑ j ∈ Finset.range (p k), matrixBrownianLinearIncrement B H₀ (w k j) (w k (j+1)-w k j)
    (fun p => matrixBrownianRankTestAt (hr k j) i p - matrixBrownianRankTestAt (hs k j) i p) ω)^2 =
      (matrixBrownianRankGridSum B H₀ (t k) (m k) ω i -
        matrixBrownianRankGridSum B H₀ (u k) (l k) ω i)^2
  congr 1
  unfold matrixBrownianRankGridSum
  rw [(Et k).sum_rankIncrement_eq_refined B H₀ (ht k) (hw k) i ω,
    (Eu k).sum_rankIncrement_eq_refined B H₀ (hu k) (hw k) i ω, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => matrixBrownianLinearIncrement_sub_test B H₀ (w k j)
    (w k (j+1) - w k j) (matrixBrownianRankTestAt (hr k j) i) (matrixBrownianRankTestAt (hs k j) i) ω

end LevyProbe
