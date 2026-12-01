module

public import Gaussian.GOEFourierTranslation
public import Gaussian.GOEFourierCentralLabels

/-! Translation and label restriction for the same central GOE Fourier band.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- Apply a first-coordinate frequency cutoff to a test in the original unfolded coordinates. -/
def goeFourierBandTupleTest {k : ℕ} (Q : (Fin (k + 1) → ℝ) → ℂ) (χ : ℝ → ℂ)
    (v : Fin (k + 1) → ℝ) : ℂ :=
  let p := factorialRelativeCoordinates k v
  shiftFourierBandEval (Q ∘ (factorialRelativeCoordinates k).symm) χ p.1 p.2

set_option maxHeartbeats 600000 in
/-- The Fourier band obeys (7.29) for all ordered tuples and (7.30) at every polynomial rate. -/
theorem goeFourierBandTupleTest_goe_bounds {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    {Q : (Fin (k + 1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hC : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) :
    (∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s h : ℝ, |s| ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      |h| ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ (goeFourierBandTupleTest Q χ) (s + h) -
        goeUnfoldedFactorialExpectation (n := n) Finset.univ (goeFourierBandTupleTest Q χ) s‖ ≤
        B * (n : ℝ) ^ (-(1 / 4 : ℝ))) ∧
    (∀ D : ℝ, ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ 10 * (n : ℝ) ^ (δ / 2) →
      ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ (goeFourierBandTupleTest Q χ) s -
        goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊)
          (goeFourierBandTupleTest Q χ) s‖ ≤ B * (n : ℝ) ^ (-D)) := by
  let P := Q ∘ (factorialRelativeCoordinates k).symm
  let F (p : ℝ × (Fin k → ℝ)) := shiftFourierBandEval P χ p.1 p.2
  let K := Prod.snd '' tsupport P
  have hP : ContDiff ℝ ∞ P := hQ.comp (factorialRelativeCoordinates k).symm.contDiff
  have hPC : HasCompactSupport P := hC.comp_homeomorph (factorialRelativeCoordinates k).symm.toHomeomorph
  have hF : Continuous F := continuous_shiftFourierBandEval hP hPC hχ.continuous hχC
  have hK : IsCompact K := hPC.image continuous_snd
  have hZero (a : ℝ) (w : Fin k → ℝ) (hw : w ∉ K) : F (a, w) = 0 :=
    shiftFourierBandEval_eq_zero_of_notMem_projection χ a hw
  obtain ⟨L, hL, hSupp⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Fin k → ℝ)
  have hDom (w : Fin k → ℝ) (hw : w ∈ K) (i : Fin k) : |w i| ≤ L := by
    have hNorm : ‖w‖ ≤ L := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hw
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w i).trans hNorm
  have hRel (a : ℝ) (w : Fin k → ℝ) (hw : ¬∀ i : Fin k, |w i| ≤ L) : F (a, w) = 0 :=
    hZero a w (fun hw' => hw (hDom w hw'))
  have hTail (m : ℕ) : ∃ C ≥ 0, ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C :=
    exists_norm_shiftFourierBandEval_decay_le hP hPC hχ hχC m
  have hEq : F ∘ factorialRelativeCoordinates k = goeFourierBandTupleTest Q χ := rfl
  constructor
  · have h := exists_eventually_norm_goeUnfoldedFactorialExpectation_shift_add_sub_le hK hL.le hDom hF hZero hTail
    simpa only [hEq] using h
  · intro D
    have h := exists_eventually_norm_goeUnfoldedFactorialExpectation_sub_centralLabels_le hδ hδ' hL.le hF hRel hTail D
    simpa only [hEq] using h

/-- The actual central GOE band expectation is nearly constant on the shift window used for Gaussian inversion. -/
theorem exists_eventually_norm_goeFourierBandCentral_shift_add_sub_le {k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) {Q : (Fin (k + 1) → ℝ) → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hC : HasCompactSupport Q) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχC : HasCompactSupport χ) : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s h : ℝ,
      |s| ≤ 5 * (n : ℝ) ^ (δ / 2) → |h| ≤ 5 * (n : ℝ) ^ (δ / 2) →
      let J := goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊
      ‖goeUnfoldedFactorialExpectation J (goeFourierBandTupleTest Q χ) (s + h) -
        goeUnfoldedFactorialExpectation J (goeFourierBandTupleTest Q χ) s‖ ≤
        B * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨⟨C, hC₀, hFull⟩, hCentral⟩ := goeFourierBandTupleTest_goe_bounds hδ hδ' hQ hC hχ hχC
  obtain ⟨D, hD, hRestrict⟩ := hCentral (1 / 4)
  refine ⟨2 * D + C, by positivity, ?_⟩
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) - δ / 2 by linarith)).comp hNat
  have hLarge := hT.eventually_ge_atTop 5
  filter_upwards [hFull, hRestrict, hLarge, eventually_gt_atTop (0 : ℕ)] with n hF hJ hGrowth hn
  intro s h hs hh
  let q := (n : ℝ) ^ (δ / 2)
  let r := (n : ℝ) ^ (1 / 4 : ℝ)
  let u := (n : ℝ) ^ (-(1 / 4 : ℝ))
  let J := goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊
  let G := goeFourierBandTupleTest Q χ
  let U (t : ℝ) := goeUnfoldedFactorialExpectation (n := n) Finset.univ G t
  let A (t : ℝ) := goeUnfoldedFactorialExpectation J G t
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 ≤ q := Real.rpow_nonneg hn'.le _
  have hFive : 5 * q ≤ r := by
    change 5 ≤ (n : ℝ) ^ ((1 / 4 : ℝ) - δ / 2) at hGrowth
    refine (mul_le_mul_of_nonneg_right hGrowth hq).trans_eq ?_
    unfold q r
    rw [← Real.rpow_add hn', sub_add_cancel]
  have hs' : |s| ≤ 10 * q := hs.trans (by linarith only [hq])
  have hSum : |s + h| ≤ 10 * q := (abs_add_le _ _).trans ((add_le_add hs hh).trans_eq (by ring))
  have hF' : ‖U (s + h) - U s‖ ≤ C * u := hF s h (hs.trans hFive) (hh.trans hFive)
  have hJ₁ : ‖A (s + h) - U (s + h)‖ ≤ D * u := by
    rw [norm_sub_rev]
    exact hJ (s + h) hSum
  have hJ₂ : ‖U s - A s‖ ≤ D * u := hJ s hs'
  change ‖A (s + h) - A s‖ ≤ (2 * D + C) * u
  rw [show A (s + h) - A s =
    ((A (s + h) - U (s + h)) + (U (s + h) - U s)) + (U s - A s) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hJ₁ hF') hJ₂).trans_eq (by ring)

end LevyProbe
