module

public import Gaussian.GOERigidityAdapter
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact oscillator coordinates for the Gaussian orthogonal joint density.

The starting density is Jun Yin's `Rigidity.gbeLaw_eq_muStar`, transported to the manuscript
ensemble by `GOERigidityAdapter`. The source pin and license are recorded in `Rigidity/UPSTREAM.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Rigidity Set
open scoped ENNReal BigOperators

namespace LevyProbe

private theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : X → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_map_equiv _ e, ← lintegral_indicator (e.measurable hs)]
  congr 1
  funext x
  by_cases h : e x ∈ s <;> simp [h, Set.mem_preimage]

private theorem map_restrict_eq_restrict_map {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (he : e ⁻¹' s = s) :
    (μ.restrict s).map e = (μ.map e).restrict s := by
  ext t ht
  rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht), Measure.restrict_apply ht,
    Measure.map_apply e.measurable (ht.inter hs), preimage_inter, he]

/-- The unnormalized ordered GOE joint weight on the Hermite oscillator scale. -/
def goeOscillatorWeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  vandermonde x * Real.exp (-(1 / 2) * ∑ i, x i ^ 2)

/-- The unnormalized real oscillator weight is Borel measurable. -/
theorem measurable_goeOscillatorWeight (n : ℕ) : Measurable (goeOscillatorWeight (n := n)) := by
  unfold goeOscillatorWeight vandermonde
  fun_prop

private theorem gbeWeight_one_smul_inv {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let c := Real.sqrt ((n : ℝ) / 2)
    gbeWeight 1 n (c⁻¹ • x) = (c⁻¹) ^ Fintype.card {q : Fin n × Fin n // q.1 < q.2} *
      goeOscillatorWeight x := by
  dsimp only
  let c := Real.sqrt ((n : ℝ) / 2)
  have hc₀ : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc : c ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hcoeff : (n : ℝ) / 4 * c⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hc]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  unfold gbeWeight goeOscillatorWeight vandermonde
  rw [Real.rpow_one, one_mul]
  have hV : (∏ p : {q : Fin n × Fin n // q.1 < q.2}, ((c⁻¹ • x) p.val.2 - (c⁻¹ • x) p.val.1)) =
      c⁻¹ ^ Fintype.card {q : Fin n × Fin n // q.1 < q.2} *
        ∏ p : {q : Fin n × Fin n // q.1 < q.2}, (x p.val.2 - x p.val.1) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hV, mul_assoc]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, neg_mul, ← mul_assoc]
  change Real.exp (-(n / 4 * c⁻¹ ^ 2 * ∑ i, x i ^ 2)) = _
  rw [hcoeff]

/-- The ordered GOE oscillator density is exactly the normalized Vandermonde–Gaussian weight. -/
theorem map_ascendingGOEEigenvalue_goe_oscillator {n : ℕ} (hn : 0 < n) :
    ((goe n).map ascendingGOEEigenvalue).map (Real.sqrt ((n : ℝ) / 2) • ·) =
      (∫⁻ x in chamber n, ENNReal.ofReal (goeOscillatorWeight x))⁻¹ •
        (volume.restrict (chamber n)).withDensity (fun x => ENNReal.ofReal (goeOscillatorWeight x)) := by
  let c := Real.sqrt ((n : ℝ) / 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  let μ : Measure (Fin n → ℝ) := volume
  let f (x : Fin n → ℝ) := ENNReal.ofReal (gbeWeight 1 n x)
  let g (x : Fin n → ℝ) := ENNReal.ofReal (goeOscillatorWeight x)
  let A := ENNReal.ofReal (abs (c ^ n)⁻¹)
  let B := ENNReal.ofReal ((c⁻¹) ^ Fintype.card {q : Fin n × Fin n // q.1 < q.2})
  let H := (μ.restrict (chamber n)).withDensity g
  let C := (∫⁻ x in chamber n, f x ∂μ)⁻¹ * A * B
  have hch : e ⁻¹' chamber n = chamber n := by
    ext x
    change StrictMono (c • x) ↔ StrictMono x
    simp only [StrictMono, Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_of_pos_left hc]
  have hμ : μ.map e = A • μ := by
    change Measure.map (c • ·) μ = _
    rw [Measure.map_addHaar_smul μ hc.ne', Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hf : f ∘ e.symm = B • g := by
    funext x
    change ENNReal.ofReal (gbeWeight 1 n (c⁻¹ • x)) = _
    rw [gbeWeight_one_smul_inv hn]
    exact ENNReal.ofReal_mul (by positivity)
  have hm : ((goe n).map ascendingGOEEigenvalue).map e = C • H := by
    rw [map_ascendingGOEEigenvalue_goe, muStar, Measure.map_smul _ e.measurable.aemeasurable, map_withDensity_equiv,
      map_restrict_eq_restrict_map e μ (isOpen_chamber n).measurableSet hch, hμ,
      Measure.restrict_smul, hf, withDensity_smul_measure,
      withDensity_smul B ((measurable_goeOscillatorWeight n).ennreal_ofReal)]
    simp only [C, H, f, μ, smul_smul]
    congr 1
    ac_rfl
  have hprob : IsProbabilityMeasure (((goe n).map ascendingGOEEigenvalue).map e) := by
    have hE : Measurable (ascendingGOEEigenvalue (n := n)) :=
      Measurable.of_eval (fun i => measurable_sortedEigenvalue i.rev)
    have : IsProbabilityMeasure ((goe n).map ascendingGOEEigenvalue) :=
      (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hmass : C * H univ = 1 := by
    rw [← smul_eq_mul, ← smul_apply, ← hm]
    exact hprob.measure_univ
  have hnz : H univ ≠ 0 := by intro h; simp [h] at hmass
  have hfinite : H univ ≠ ∞ := by
    intro h
    by_cases hc' : C = 0 <;> simp [hc', h, ENNReal.mul_top] at hmass
  have hC : C = (H univ)⁻¹ := by
    calc
      C = C * (H univ)⁻¹ * H univ := (ENNReal.inv_mul_cancel_right hnz hfinite).symm
      _ = C * H univ * (H univ)⁻¹ := by ac_rfl
      _ = _ := by rw [hmass, one_mul]
  change ((goe n).map ascendingGOEEigenvalue).map e = _
  rw [hm, hC]
  unfold H
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end LevyProbe
