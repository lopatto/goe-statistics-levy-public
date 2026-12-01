module

public import Gaussian.DysonClusterGaussianPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded time-integrated drift preserves the Brownian scale of each noise moment. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

private theorem pow_add_nonneg_le_two_pow_mul_sum_pow {b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (p : ℕ) :
    (b+d)^p ≤ 2^p*(b^p+d^p) := by
  rcases le_total b d with h | h
  · calc
      _ ≤ (2*d)^p := pow_le_pow_left₀ (add_nonneg hb hd) (by linarith) p
      _ = 2^p*d^p := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · calc
      _ ≤ (2*b)^p := pow_le_pow_left₀ (add_nonneg hb hd) (by linarith) p
      _ = 2^p*b^p := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- If a fresh increment has a moment of order `u^p` and the finite variation
increment is bounded by a multiple of `u²`, their total norm has the same
moment order on meshes with `u≤1`. -/
theorem integral_cluster_increment_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B D : Ω → ℝ) (p : ℕ) {u C K : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hK : 0 ≤ K)
    (hB₀ : ∀ᵐ w ∂P, 0 ≤ B w) (hD₀ : ∀ᵐ w ∂P, 0 ≤ D w ∧ D w ≤ K*u^2)
    (hBm : AEMeasurable B P) (hDm : AEMeasurable D P)
    (hI : Integrable (fun w => B w^p) P) (hE : (∫ w, B w^p ∂P) ≤ C*u^p) :
    Integrable (fun w => (B w+D w)^p) P ∧
      (∫ w, (B w+D w)^p ∂P) ≤ (2:ℝ)^p*(C+K^p)*u^p := by
  have hDom : ∀ᵐ w ∂P, |(B w+D w)^p| ≤ (2:ℝ)^p*(B w^p+(K*u)^p) := by
    filter_upwards [hB₀,hD₀] with w hb hd
    have hD : D w ≤ K*u := hd.2.trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu₁)]) hK)
    rw [abs_of_nonneg (pow_nonneg (add_nonneg hb hd.1) _)]
    exact (pow_add_nonneg_le_two_pow_mul_sum_pow hb hd.1 p).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ hd.1 hD p)) (by positivity))
  have hUp : Integrable (fun w => (2:ℝ)^p*(B w^p+(K*u)^p)) P :=
    (hI.add (integrable_const _)).const_mul _
  have hI' : Integrable (fun w => (B w+D w)^p) P := hUp.mono'
    ((hBm.add hDm).pow_const p).aestronglyMeasurable (hDom.mono fun _ h => by
      simpa only [Real.norm_eq_abs] using h)
  refine ⟨hI',(integral_mono_ae hI' hUp
    (hDom.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul,integral_add hI (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul,mul_pow]
  have hSum := mul_le_mul_of_nonneg_left (add_le_add hE
    (le_refl (K^p*u^p))) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p)
  exact hSum.trans_eq (by ring)

/-- The first six moments of a fresh Gaussian vector plus bounded drift have
one constant independent of the variance and the choice of drift. -/
theorem exists_cluster_gaussian_drift_moments_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {v : ℝ≥0}, v ≤ 1 →
      ∀ (B D : Ω → ι → ℝ),
      HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 v) P → AEMeasurable D P →
      (∀ᵐ w ∂P, ‖D w‖ ≤ K*(v:ℝ)) → ∀ k : ℕ, k ≤ 6 →
      Integrable (fun w => (‖B w‖+‖D w‖)^k) P ∧
        (∫ w, (‖B w‖+‖D w‖)^k ∂P) ≤ C*(Real.sqrt (v:ℝ))^k := by
  let c (k : ℕ) : ℝ := (Fintype.card ι:ℝ)*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1)
  let a (k : ℕ) : ℝ := (2:ℝ)^k*(c k+K^k)
  have hc (k : ℕ) : 0 ≤ c k := mul_nonneg (by positivity)
    (integral_nonneg fun x => pow_nonneg (abs_nonneg x) k)
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (by positivity) (add_nonneg (hc k) (pow_nonneg hK k))
  let C := ∑ k ∈ Finset.range 7, a k
  refine ⟨C, Finset.sum_nonneg (fun k _ => ha k), ?_⟩
  intro P v hv B D hB hD hδ k hk
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let u := Real.sqrt (v:ℝ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₁ : u ≤ 1 := by
    have hv' : (v:ℝ) ≤ 1 := hv
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv'
  have hu₂ : u^2 = (v:ℝ) := Real.sq_sqrt v.coe_nonneg
  obtain ⟨hI,hE⟩ := integrable_norm_pow_centeredGaussianVec hB k
  have hE' : (∫ w, ‖B w‖^k ∂P) ≤ c k*u^k := hE.trans_eq (by unfold c u; ring)
  obtain ⟨hInt, hEst⟩ := integral_cluster_increment_pow_le
    (fun w => ‖B w‖) (fun w => ‖D w‖) k hu hu₁ hK
    (ae_of_all _ fun w => norm_nonneg (B w)) (hδ.mono fun w hw => ⟨norm_nonneg _, hu₂ ▸ hw⟩)
    hB.aemeasurable.norm hD.norm hI hE'
  refine ⟨hInt, hEst.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu _))⟩
  exact Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_range.mpr (by omega))

end LevyProbe
