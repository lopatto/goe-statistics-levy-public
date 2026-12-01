module

public import Gaussian.GOEDecimationConcentration
public import Gaussian.GOEGUECountMean
public import Gaussian.GOEOscillatorCompression

/-! Half-line count comparison and centered concentration at every oscillator cutoff. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- On the joint adjacent GOE carrier, an arbitrary half-line prefix count
is twice its even-rank count up to a one-point discrepancy. -/
theorem ae_coordinateCount_Iio_goeDecimatedPair_bounds {n : ℕ} (hn : 0 < n) (r : ℝ) :
    ∀ᵐ p : GoeDecimationPair n ∂goeDecimationPairLaw n,
      2 * coordinateCount (Iio r) (goeDecimatedPair p) ≤
        coordinateCount (Iio r) p.1 + coordinateCount (Iio r) p.2 ∧
      coordinateCount (Iio r) p.1 + coordinateCount (Iio r) p.2 ≤
        2 * coordinateCount (Iio r) (goeDecimatedPair p) + 1 := by
  filter_upwards [ae_injective_goeDecimationPair hn] with p hp
  let x := (tupleAppendEquiv n (n + 1)) p
  obtain ⟨hCount, hMono⟩ := sortDistinctTuple_count_and_strictMono hp (Iio r)
  have h := coordinateCount_Iio_bounds_evenRankSubtuple hMono.monotone r
  change 2 * coordinateCount (Iio r) (goeDecimatedPair p) ≤ coordinateCount (Iio r) (sortDistinctTuple x) ∧
    coordinateCount (Iio r) (sortDistinctTuple x) ≤ 2 * coordinateCount (Iio r) (goeDecimatedPair p) + 1 at h
  rwa [hCount, tupleAppendEquiv_apply, coordinateCount_append] at h

private theorem goeOscillatorCountMean_add_succ_bounds {n : ℕ} (hn : 0 < n) (r : ℝ) :
    let T := (hermiteRestrictionGram n (Iio r)).trace
    2 * T ≤ goeOscillatorCountMean n r + goeOscillatorCountMean (n + 1) r ∧
      goeOscillatorCountMean n r + goeOscillatorCountMean (n + 1) r ≤ 2 * T + 1 := by
  let μ := goeDecimationPairLaw n
  let α (p : GoeDecimationPair n) := (coordinateCount (Iio r) p.1 : ℝ)
  let β (p : GoeDecimationPair n) := (coordinateCount (Iio r) p.2 : ℝ)
  let γ (p : GoeDecimationPair n) := (coordinateCount (Iio r) (goeDecimatedPair p) : ℝ)
  let T := (hermiteRestrictionGram n (Iio r)).trace
  have hIntA : Integrable α μ := integrable_coordinateCount_test μ measurableSet_Iio measurable_fst Nat.cast
  have hIntB : Integrable β μ := integrable_coordinateCount_test μ measurableSet_Iio measurable_snd Nat.cast
  have hIntG : Integrable γ μ :=
    integrable_coordinateCount_test μ measurableSet_Iio (measurable_goeDecimatedPair n) Nat.cast
  have hA : (∫ p, α p ∂μ) = goeOscillatorCountMean n r := by
    unfold μ goeDecimationPairLaw α goeOscillatorCountMean
    rw [integral_fun_fst (fun x : Fin n → ℝ => (coordinateCount (Iio r) x : ℝ)), probReal_univ, one_smul]
  have hB : (∫ p, β p ∂μ) = goeOscillatorCountMean (n + 1) r := by
    unfold μ goeDecimationPairLaw β goeOscillatorCountMean
    rw [integral_fun_snd (fun x : Fin (n + 1) → ℝ => (coordinateCount (Iio r) x : ℝ)), probReal_univ, one_smul]
  have hG : (∫ p, γ p ∂μ) = T :=
    (integral_goeDecimatedPair_count hn (s := Iio r) measurableSet_Iio Nat.cast).trans
      (integral_coordinateCount_gueOscillatorModel_eq_trace n measurableSet_Iio)
  have hPoint : ∀ᵐ p ∂μ, 2 * γ p ≤ α p + β p ∧ α p + β p ≤ 2 * γ p + 1 := by
    filter_upwards [ae_coordinateCount_Iio_goeDecimatedPair_bounds hn r] with p hp
    obtain ⟨hLo, hHi⟩ := hp
    dsimp [α, β, γ]
    exact ⟨by exact_mod_cast hLo, by exact_mod_cast hHi⟩
  have hCountSum : (∫ p, α p + β p ∂μ) = goeOscillatorCountMean n r + goeOscillatorCountMean (n + 1) r := by
    rw [integral_add hIntA hIntB, hA, hB]
  have hTwice : (∫ p, 2 * γ p ∂μ) = 2 * T := by rw [integral_const_mul, hG]
  have hBound := integral_mono_ae (hIntA.add hIntB) ((hIntG.const_mul 2).add (integrable_const 1))
      (hPoint.mono fun _ h => h.2)
  change (∫ p, α p + β p ∂μ) ≤ ∫ p, 2 * γ p + 1 ∂μ at hBound
  rw [integral_add (hIntG.const_mul 2) (integrable_const _), hCountSum, hTwice,
    integral_const, probReal_univ, one_smul] at hBound
  have hBelow := integral_mono_ae (hIntG.const_mul 2) (hIntA.add hIntB) (hPoint.mono fun _ h => h.1)
  change (∫ p, 2 * γ p ∂μ) ≤ ∫ p, α p + β p ∂μ at hBelow
  rw [hTwice, hCountSum] at hBelow
  exact ⟨hBelow, hBound⟩

/-- The GOE count mean differs from the GUE restriction trace by at most one half. -/
theorem abs_goeOscillatorCountMean_sub_trace_le {n : ℕ} (hn : 0 < n) (r : ℝ) :
    |goeOscillatorCountMean n r - (hermiteRestrictionGram n (Iio r)).trace| ≤ 1 / 2 := by
  obtain ⟨hLo, hHi⟩ := goeOscillatorCountMean_add_succ_bounds hn r
  obtain ⟨hA, hB⟩ := goeOscillatorCountMean_succ_bounds hn r
  exact abs_le.mpr ⟨by linarith only [hLo, hB], by linarith only [hHi, hA]⟩

private theorem one_le_integral_exp_centered_goeOscillatorCount {n : ℕ} (r t : ℝ) :
    1 ≤ ∫ x : Fin n → ℝ, Real.exp (t * ((coordinateCount (Iio r) x : ℝ) - goeOscillatorCountMean n r))
      ∂orderedGoeOscillatorLaw n := by
  let μ := orderedGoeOscillatorLaw n
  let a := goeOscillatorCountMean n r
  let X (x : Fin n → ℝ) := (coordinateCount (Iio r) x : ℝ)
  have hX : Integrable X μ := integrable_coordinateCount_test μ measurableSet_Iio measurable_id Nat.cast
  have hL : Integrable (fun x : Fin n → ℝ => t * (X x - a)) μ :=
    (hX.sub (integrable_const a)).const_mul t
  have he : Integrable (fun x : Fin n → ℝ => Real.exp (t * (X x - a))) μ :=
    integrable_coordinateCount_test μ (s := Iio r) measurableSet_Iio measurable_id
      (fun j => Real.exp (t * ((j : ℝ) - a)))
  have h := integral_mono (hL.add (integrable_const (1 : ℝ))) he (fun x => Real.add_one_le_exp _)
  change (∫ x, t * (X x - a) + 1 ∂μ) ≤ ∫ x, Real.exp (t * (X x - a)) ∂μ at h
  rw [integral_add hL (integrable_const _), integral_const_mul, integral_sub hX (integrable_const a),
    show (∫ x, X x ∂μ) = a from rfl] at h
  simpa [μ] using h

/-- A GOE half-line count centered at the exact unitary mean has an exponential
moment controlled by the unitary variance at the same cutoff. -/
theorem integral_exp_centered_coordinateCount_Iio_orderedGoeOscillatorLaw_le {n : ℕ} (hn : 0 < n)
    (r : ℝ) {t : ℝ} (ht : |2 * t| ≤ 1) :
    let A := hermiteRestrictionGram n (Iio r)
    (∫ x : Fin n → ℝ, Real.exp (t * ((coordinateCount (Iio r) x : ℝ) - A.trace))
      ∂orderedGoeOscillatorLaw n) ≤ Real.exp (3 * |t| / 2 + (2 * t) ^ 2 * (A * (1 - A)).trace) := by
  intro A
  let μ := goeDecimationPairLaw n
  let a := goeOscillatorCountMean n r
  let b := goeOscillatorCountMean (n + 1) r
  let X (j : ℕ) := Real.exp (t * ((j : ℝ) - a))
  let Y (j : ℕ) := Real.exp (t * ((j : ℝ) - b))
  let Z (j : ℕ) := Real.exp (2 * t * ((j : ℝ) - A.trace))
  let U := ∫ x : Fin n → ℝ, X (coordinateCount (Iio r) x) ∂orderedGoeOscillatorLaw n
  let W := ∫ x : Fin (n + 1) → ℝ, Y (coordinateCount (Iio r) x) ∂orderedGoeOscillatorLaw (n + 1)
  have hX := integrable_coordinateCount_test (orderedGoeOscillatorLaw n) (s := Iio r)
    measurableSet_Iio measurable_id X
  have hY := integrable_coordinateCount_test (orderedGoeOscillatorLaw (n + 1)) (s := Iio r)
    measurableSet_Iio measurable_id Y
  have hZ : Integrable (fun p : GoeDecimationPair n => Z (coordinateCount (Iio r) (goeDecimatedPair p))) μ :=
    integrable_coordinateCount_test μ measurableSet_Iio (measurable_goeDecimatedPair n) Z
  obtain ⟨hMeanLo, hMeanHi⟩ := goeOscillatorCountMean_add_succ_bounds hn r
  have hPoint : ∀ᵐ p : GoeDecimationPair n ∂μ,
      X (coordinateCount (Iio r) p.1) * Y (coordinateCount (Iio r) p.2) ≤
      Real.exp |t| * Z (coordinateCount (Iio r) (goeDecimatedPair p)) := by
    filter_upwards [ae_coordinateCount_Iio_goeDecimatedPair_bounds hn r] with p hp
    have hLo : 2 * (coordinateCount (Iio r) (goeDecimatedPair p) : ℝ) ≤
        (coordinateCount (Iio r) p.1 : ℝ) + coordinateCount (Iio r) p.2 := by exact_mod_cast hp.1
    have hHi : (coordinateCount (Iio r) p.1 : ℝ) + coordinateCount (Iio r) p.2 ≤
        2 * (coordinateCount (Iio r) (goeDecimatedPair p) : ℝ) + 1 := by exact_mod_cast hp.2
    let e : ℝ := (coordinateCount (Iio r) p.1 : ℝ) + coordinateCount (Iio r) p.2 -
      2 * (coordinateCount (Iio r) (goeDecimatedPair p) : ℝ) - (a + b - 2 * A.trace)
    have hErr : |e| ≤ 1 := by
      change 2 * A.trace ≤ a + b at hMeanLo
      change a + b ≤ 2 * A.trace + 1 at hMeanHi
      unfold e
      exact abs_le.mpr ⟨by linarith only [hLo, hMeanHi], by linarith only [hHi, hMeanLo]⟩
    have h : t * e ≤ |t| := by
      calc
        _ ≤ |t * e| := le_abs_self _
        _ = |t| * |e| := abs_mul _ _
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hErr (abs_nonneg _)
        _ = _ := mul_one _
    unfold X Y Z
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    unfold e at h
    linarith only [h]
  have hI := integral_mono_ae (hX.mul_prod hY) (hZ.const_mul _) hPoint
  change (∫ p : GoeDecimationPair n, X (coordinateCount (Iio r) p.1) * Y (coordinateCount (Iio r) p.2) ∂μ) ≤
    ∫ p : GoeDecimationPair n, Real.exp |t| * Z (coordinateCount (Iio r) (goeDecimatedPair p)) ∂μ at hI
  have hProd : (∫ p : GoeDecimationPair n, X (coordinateCount (Iio r) p.1) *
      Y (coordinateCount (Iio r) p.2) ∂μ) = U * W :=
    integral_prod_mul (fun x => X (coordinateCount (Iio r) x)) (fun x => Y (coordinateCount (Iio r) x))
  rw [hProd, integral_const_mul, integral_goeDecimatedPair_count hn measurableSet_Iio Z] at hI
  have hU : 0 ≤ U := integral_nonneg fun _ => Real.exp_nonneg _
  have hBound : U ≤ Real.exp (|t| + (2 * t) ^ 2 * (A * (1 - A)).trace) := by
    calc
      _ ≤ U * W := le_mul_of_one_le_right hU (one_le_integral_exp_centered_goeOscillatorCount r t)
      _ ≤ _ := hI
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (integral_exp_centered_coordinateCount_gueOscillatorModel_le n measurableSet_Iio ht)
          (Real.exp_nonneg _)
  have hMean : t * (a - A.trace) ≤ |t| / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_goeOscillatorCountMean_sub_trace_le hn r) (abs_nonneg _)).trans_eq
      (by ring)
  have hEq (x : Fin n → ℝ) : Real.exp (t * ((coordinateCount (Iio r) x : ℝ) - A.trace)) =
      Real.exp (t * (a - A.trace)) * X (coordinateCount (Iio r) x) := by
    unfold X
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hEq]
  rw [integral_const_mul]
  change Real.exp (t * (a - A.trace)) * U ≤ _
  calc
    _ ≤ Real.exp (|t| / 2) * Real.exp (|t| + (2 * t) ^ 2 * (A * (1 - A)).trace) :=
      mul_le_mul (Real.exp_le_exp.mpr hMean) hBound hU (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end LevyProbe
