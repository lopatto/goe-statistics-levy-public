module

public import Gaussian.GOESignConjugation
public import Gaussian.QuadraticTraceConcentration
import Gaussian.GOEConditioning

/-! The Frobenius estimate for the signed off-diagonal resolvent test. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- The zero-diagonal part of a matrix, with both sides weighted by the test direction. -/
def weightedOffDiagonal {J : Type*} [DecidableEq J] (A : Matrix J J ℂ) (q : J → ℝ) :
    Matrix J J ℂ :=
  Matrix.of fun i j => if i = j then 0 else (q i : ℂ) * A i j * (q j : ℂ)

/-- A product bound for squared entries controls the weighted Frobenius norm. -/
theorem sqrt_sum_norm_weightedOffDiagonal_sq_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (q u : J → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, 0 ≤ u i)
    (hA : ∀ i j, i ≠ j → ‖A i j‖^2 ≤ B^2 * u i * u j) :
    Real.sqrt (∑ i, ∑ j, ‖weightedOffDiagonal A q i j‖^2) ≤
      B * ∑ i, q i ^ 2 * u i := by
  have h : (∑ i, ∑ j, ‖weightedOffDiagonal A q i j‖^2) ≤
      B^2 * (∑ i, q i ^ 2 * u i)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, B^2 * (q i ^ 2 * u i) * (q j ^ 2 * u j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [weightedOffDiagonal, Matrix.of_apply, ite_eq_left hij, norm_zero,
            zero_pow (by decide : 2 ≠ 0)]
          exact mul_nonneg (mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg (q i)) (hu i)))
            (mul_nonneg (sq_nonneg (q j)) (hu j))
        · simp only [weightedOffDiagonal, Matrix.of_apply, ite_eq_right hij, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          calc
            _ ≤ q i ^ 2 * (B^2 * u i * u j) * q j ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hA i j hij) (sq_nonneg (q i))) (sq_nonneg (q j))
            _ = _ := by ring
      _ = _ := by
        rw [pow_two (∑ i, q i ^ 2 * u i), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  have hs := Real.sqrt_le_sqrt h
  have hTotal : 0 ≤ B * ∑ i, q i ^ 2 * u i :=
    mul_nonneg hB (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (q i)) (hu i))
  rw [← mul_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg hTotal] at hs
  exact hs

/-- The off-diagonal directional resolvent after random sign conjugation is a Rademacher form. -/
theorem sum_offDiagonal_resolvent_signDiagonal {n : ℕ}
    (σ q : Fin n → ℝ) (x : UpperEntries n) (E η : ℝ) (hη : η ≠ 0) :
    (∑ i, ∑ j, weightedOffDiagonal
      (Matrix.of (fun a b => resolventEntry (orthogonalConjugation (signDiagonal σ) x) a b E η)) q i j) =
    realRowQuadraticForm (weightedOffDiagonal
      (Matrix.of (fun a b => resolventEntry x a b E η)) q) (fun i => realSign (σ i)) := by
  simp only [realRowQuadraticForm, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [weightedOffDiagonal, hij]
  · simp only [weightedOffDiagonal, Matrix.of_apply, ite_eq_right hij,
      resolventEntry_signDiagonal σ x i j E η hη]
    ring

open MeasureTheory Set TauCeti.Probability in
/-- On a measurable good event, a frozen weighted norm bound supplies the signed
off-diagonal tail for a Gaussian perturbation of a deterministic diagonal matrix. -/
theorem measureReal_gaussianFrom_offDiagonalDirectional_le_of_good {n : ℕ}
    (V : UpperEntries n) (hV : ∀ i j, i ≠ j → symmetricFill V i j = 0)
    (s : ℝ) (q : Fin n → ℝ) (E η : ℝ) (hη : η ≠ 0)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G) {B L : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hWeight : ∀ y ∈ G, ∑ i, ∑ j,
      ‖weightedOffDiagonal (Matrix.of (fun a b => resolventEntry y a b E η)) q i j‖^2 ≤ B^2) :
    (gaussianFrom V s).real {y | 200000*L^2*B < ‖∑ i, ∑ j,
      weightedOffDiagonal (Matrix.of (fun a b => resolventEntry y a b E η)) q i j‖} ≤
    (gaussianFrom V s).real Gᶜ + 2*Real.exp (-L^2) := by
  let μ := gaussianFrom V s
  let R := Measure.pi fun _ : Fin n => rademacherMeasure
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability V s
  let _ : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let A (y : UpperEntries n) := weightedOffDiagonal
    (Matrix.of (fun a b => resolventEntry y a b E η)) q
  let t := 200000*L^2*B
  let ε := 2*Real.exp (-L^2)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  let bad : Set (UpperEntries n) := {y | t < ‖∑ i, ∑ j, A y i j‖}
  have hCoeff (i j : Fin n) : Measurable (fun y : UpperEntries n => A y i j) := by
    by_cases h : i = j
    · simp only [A, weightedOffDiagonal, Matrix.of_apply, ite_eq_left h, measurable_const]
    · simp only [A, weightedOffDiagonal, Matrix.of_apply, ite_eq_right h]
      exact (measurable_const.mul (continuous_resolventEntry i j E η hη).measurable).mul
        measurable_const
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hCoeff i j).norm
  let T (p : (Fin n → ℝ) × UpperEntries n) :=
    (p.1, orthogonalConjugation (signDiagonal p.1) p.2)
  have hT : Measurable T :=
    measurable_fst.prodMk (measurable_orthogonalConjugation_signDiagonal n)
  let C : Set ((Fin n → ℝ) × UpperEntries n) := T ⁻¹' (Prod.snd ⁻¹' bad)
  let S : Set ((Fin n → ℝ) × UpperEntries n) := Prod.snd ⁻¹' G ∩ C
  have hC : MeasurableSet C := (hbad.preimage measurable_snd).preimage hT
  have hS : MeasurableSet S := (hG.preimage measurable_snd).inter hC
  have hLaw : (R.prod μ) C = μ bad := by
    change (R.prod μ) (T ⁻¹' (Prod.snd ⁻¹' bad)) = _
    rw [← Measure.map_apply hT (hbad.preimage measurable_snd),
      show (R.prod μ).map T = R.prod μ from map_prod_gaussianFrom_signDiagonal R V hV s,
      ← Measure.map_apply measurable_snd hbad, Measure.map_snd_prod, measure_univ, one_smul]
  have hSlice (y : UpperEntries n) :
      R ((fun σ => (σ,y)) ⁻¹' S) ≤ ENNReal.ofReal ε := by
    by_cases hy : y ∈ G
    · let tail : Set (Fin n → ℝ) :=
        {σ | 200000*L^2*Real.sqrt (∑ i, ∑ j, ‖A y i j‖^2) < ‖realRowQuadraticForm (A y) σ‖}
      have hFrob := Real.sqrt_le_sqrt (hWeight y hy)
      change Real.sqrt (∑ i, ∑ j, ‖A y i j‖^2) ≤ Real.sqrt (B^2) at hFrob
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB] at hFrob
      have hDom : R ((fun σ => (σ,y)) ⁻¹' S) ≤ R tail := by
        apply measure_mono_ae
        filter_upwards [ae_realSign_eq_rademacherArray n] with σ hσ hσS
        have hStrict : t < ‖∑ i, ∑ j,
            A (orthogonalConjugation (signDiagonal σ) y) i j‖ := hσS.2
        have hQuad := sum_offDiagonal_resolvent_signDiagonal σ q y E η hη
        rw [show (fun i => realSign (σ i)) = σ from funext hσ] at hQuad
        change (∑ i, ∑ j, A (orthogonalConjugation (signDiagonal σ) y) i j) =
          realRowQuadraticForm (A y) σ at hQuad
        rw [hQuad] at hStrict
        exact (mul_le_mul_of_nonneg_left hFrob (by positivity : 0 ≤ 200000*L^2)).trans_lt hStrict
      have hDiag (i : Fin n) : A y i i = 0 := by simp [A, weightedOffDiagonal]
      have hTail : R.real tail ≤ ε :=
        measureReal_rademacherRow_quadraticForm_log_deviation_le (A y) hDiag hL
      calc
        _ ≤ R tail := hDom
        _ = ENNReal.ofReal (R.real tail) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hTail
    · have hEmpty : ((fun σ => (σ,y)) ⁻¹' S) = ∅ := by
        ext σ
        simp [S, hy]
      simp [hEmpty]
  have hIntegrated : (R.prod μ) S ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply_symm hS]
    exact (lintegral_mono hSlice).trans (by simp)
  have hSub : C ⊆ S ∪ (univ ×ˢ Gᶜ) := by
    intro p hp
    by_cases h : p.2 ∈ G
    · exact Or.inl ⟨h,hp⟩
    · exact Or.inr ⟨mem_univ p.1,h⟩
  have hNN : μ bad ≤ ENNReal.ofReal ε + μ Gᶜ := by
    rw [← hLaw]
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (by
      rw [Measure.prod_prod, measure_univ, one_mul]
      exact add_le_add hIntegrated le_rfl))
  change μ.real bad ≤ μ.real Gᶜ + ε
  change (μ bad).toReal ≤ (μ Gᶜ).toReal + ε
  calc
    _ ≤ (ENNReal.ofReal ε + μ Gᶜ).toReal :=
      ENNReal.toReal_mono (by finiteness) hNN
    _ = _ := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.toReal_ofReal hε, add_comm]

end LevyProbe
