module

public import Gaussian.GOEFiniteKernelIdentity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Change the exact real-atom factorial density to the manuscript's
unfolded coordinates at every matrix size. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- `correlation`: the positive GOE atom density in unfolded coordinates. -/
def goeUnfoldedAtomDensity (n k : ℕ) (v : Fin k → ℝ) : ℝ :=
  goeHermiteMicroscopicScale n ^ k *
    goeAtomPartitionCoefficient n (goeHermiteMicroscopicScale n • v)

theorem goeUnfoldedAtomDensity_nonneg {n k : ℕ} (hn : 0 < n) (v : Fin k → ℝ) :
    0 ≤ goeUnfoldedAtomDensity n k v :=
  mul_nonneg (pow_nonneg (goeHermiteMicroscopicScale_pos hn).le _) (goeAtomPartitionCoefficient_nonneg _)

theorem measurable_goeUnfoldedAtomDensity (n k : ℕ) : Measurable (goeUnfoldedAtomDensity n k) := by
  have h : Measurable (fun v : Fin k → ℝ => goeHermiteMicroscopicScale n • v) := by fun_prop
  exact ((measurable_goeAtomPartitionCoefficient n k).comp h).const_mul _

theorem integrable_goeUnfoldedAtomDensity {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Integrable (goeUnfoldedAtomDensity n k) :=
  ((integrable_goeAtomPartitionCoefficient n k).comp_smul (goeHermiteMicroscopicScale_pos hn).ne').const_mul _

/-- `universalityperturbation2`: bounded unfolded GOE tests pair directly
with the marked density at every positive size, including odd size. -/
theorem factorialTest_goe_eq_integral_unfoldedAtom {n k : ℕ} (hn : 0 < n)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    factorialTest (goe n) 0 (semicircleDensity 0) F = ∫ a, F a * goeUnfoldedAtomDensity n k a := by
  let d := goeHermiteMicroscopicScale n
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  let G (a : Fin k → ℝ) := F (d⁻¹ • a)
  have hs : Measurable (fun a : Fin k → ℝ => d⁻¹ • a) := by fun_prop
  have hG : Measurable G := hF.comp hs
  have hargs (a : Fin k → ℝ) : d⁻¹ • (fun i : Fin k => Real.sqrt ((n : ℝ) / 2) * a i) =
      fun i => (n : ℝ) * semicircleDensity 0 * a i := by
    funext i
    change d⁻¹ * (Real.sqrt ((n : ℝ) / 2) * a i) = _
    rw [← goeHermiteMicroscopicScale_mul_unfolding hn]
    change d⁻¹ * ((d * ((n : ℝ) * semicircleDensity 0)) * a i) = _
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  have hfac : factorialTest (goe n) 0 (semicircleDensity 0) F = ∫ a, G a * goeAtomPartitionCoefficient n a := by
    rw [← integral_correlation_goe_oscillator_eq_atom hn hG (fun a => hM _)]
    simp only [factorialTest, sub_zero, G, hargs]
  rw [hfac]
  let μ : Measure (Fin k → ℝ) := volume
  have hchange := Measure.integral_comp_inv_smul_of_nonneg μ
    (fun a : Fin k → ℝ => F a * goeAtomPartitionCoefficient n (d • a)) hd.le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_smul, mul_inv_cancel₀ hd.ne',
    one_smul, smul_eq_mul] at hchange
  change (∫ a, G a * goeAtomPartitionCoefficient n a) =
    ∫ a, F a * (d ^ k * goeAtomPartitionCoefficient n (d • a))
  rw [hchange, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  ring

/-- `universalityperturbation2`: a pointwise density translation bound on
the test support gives the corresponding bound times the test's integral norm. -/
theorem norm_factorialTest_goe_translate_sub_le_of_unfoldedAtom {n k : ℕ} (hn : 0 < n)
    {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) (hCompact : HasCompactSupport F)
    {a b C : ℝ} (h : ∀ v ∈ tsupport F,
      ‖goeUnfoldedAtomDensity n k (fun i => v i + b) - goeUnfoldedAtomDensity n k (fun i => v i + a)‖ ≤ C) :
    ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
      C * ∫ v, ‖F v‖ := by
  let V := Fin k → ℝ
  let μ : Measure V := volume
  let r := goeUnfoldedAtomDensity n k
  let shift (t : ℝ) : V := fun _ => t
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuous hF
  have hPair (t : ℝ) :
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - t)) =
        ∫ v, F v * r (v + shift t) ∂μ := by
    let G (v : V) := F (v + (-shift t))
    have hG : Measurable G := hF.measurable.comp (measurable_id.add_const _)
    change factorialTest (goe n) 0 (semicircleDensity 0) G = _
    rw [factorialTest_goe_eq_integral_unfoldedAtom hn hG (fun v => hM _)]
    rw [← integral_add_right_eq_self (fun v => G v * r v) (shift t)]
    apply integral_congr_ae
    filter_upwards with v
    simp [G]
  have hR (t : ℝ) : Integrable (fun v : V => r (v + shift t)) μ := by
    let e := (Homeomorph.addRight (shift t)).toMeasurableEquiv
    have hE : MeasurePreserving e μ μ := measurePreserving_add_right μ (shift t)
    exact (hE.integrable_comp_emb e.measurableEmbedding).2 (integrable_goeUnfoldedAtomDensity hn k)
  have hP (t : ℝ) : Integrable (fun v : V => F v * r (v + shift t)) μ :=
    ((hR t).norm.const_mul M).mono' (hF.measurable.aestronglyMeasurable.mul (hR t).aestronglyMeasurable)
      (Eventually.of_forall fun v => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM v) (norm_nonneg _))
  have hIF : Integrable (fun v => ‖F v‖) μ :=
    hF.norm.integrable_of_hasCompactSupport hCompact.norm
  rw [hPair b, hPair a, ← integral_sub (hP b) (hP a)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPoint (v : V) :
      ‖F v * r (v + shift b) - F v * r (v + shift a)‖ ≤ C * ‖F v‖ := by
    by_cases hv : v ∈ tsupport F
    · rw [← mul_sub, norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (h v hv) (norm_nonneg _)
    · have hz : F v = 0 := by
        by_contra hne
        exact hv (subset_closure hne)
      simp [hz]
  rw [← integral_const_mul]
  exact integral_mono ((hP b).sub (hP a)).norm (hIF.const_mul C) hPoint

end LevyProbe
