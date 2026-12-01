module

public import Solution
public import Reduction.Contracts
public import Reduction.SpectrumMeasurability
public import StatementChecks.StableWitness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Statement checks for the Lévy matrix formalization

The expected-type checks compare the proved principal theorems with independently stated
expected types. The examples below use only the definitions and prove their claims independently.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace LevyProbe.StatementChecks

/-- Expected-type check for `alpha12`. -/
theorem alpha12_expected :
    ∀ {α : ℝ}, 1 < α → α < 2 → ∀ (law : EntryLaw α) (lo hi : ℝ),
      lo ≤ hi → 0 ∉ Icc lo hi →
        Delocalized (levySequence law) (Icc lo hi) ∧
          ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  @LevyProbe.alpha12

/-- Expected-type check for `alpha02`. -/
theorem alpha02_expected :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  LevyProbe.alpha02

private theorem semicircleDensity_zero_pos : 0 < semicircleDensity 0 := by
  simp only [semicircleDensity, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  exact div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left ..)))
    (mul_pos (by norm_num) Real.pi_pos)

/-- The `gapscorrelations` predicate accepts its own GOE reference at zero. -/
theorem goe_fixedEnergyUniversal : FixedEnergyUniversal goe (fun _ => semicircleDensity) 0 := by
  refine ⟨fun _ _ => semicircleDensity_zero_pos, ?_⟩
  intro k hk F smooth compact
  simp

/-- Upper entries of a scalar multiple of the identity. -/
def scalarEntries (n : ℕ) (c : ℝ) : UpperEntries n :=
  fun ij => if ij.1.1 = ij.1.2 then c else 0

private theorem symmetricFill_scalarEntries (n : ℕ) (c : ℝ) :
    symmetricFill (scalarEntries n c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rcases le_total i j with h | h
  · simp [symmetricFill, scalarEntries, min_eq_left h, max_eq_right h, Matrix.one_apply]
  · simp [symmetricFill, scalarEntries, min_eq_right h, max_eq_left h, Matrix.one_apply, eq_comm]

private theorem eigenvalue_scalarEntries (n : ℕ) (c : ℝ) (i : Fin n) :
    eigenvalue (scalarEntries n c) i = c := by
  let h := symmetricFill_isHermitian (scalarEntries n c)
  let v : Fin n → ℝ := (h.eigenvectorBasis i).ofLp
  have hv : c • v = h.eigenvalues i • v := calc
    c • v = (c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (symmetricFill (scalarEntries n c)).mulVec v :=
      congrArg (fun A => A.mulVec v) (symmetricFill_scalarEntries n c).symm
    _ = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  have hn : (⇑(h.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
    intro hz
    have hvz : h.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun hz j
    have hn1 := h.eigenvectorBasis.orthonormal.1 i
    rw [hvz, norm_zero] at hn1
    exact zero_ne_one hn1
  exact (smul_left_injective ℝ hn) hv.symm

/-- A basis eigenvector of the two-dimensional identity violates the delocalization bound. -/
theorem identity_delocalizationFailure :
    scalarEntries 2 1 ∈ delocalizationFailure (Icc (1 : ℝ) 1) (1 / 4) := by
  refine ⟨1, Pi.single (0 : Fin 2) 1, ⟨le_rfl, le_rfl⟩, ?_, ?_, 0, ?_⟩
  · rw [symmetricFill_scalarEntries, Matrix.smul_mulVec, Matrix.one_mulVec]
  · norm_num [Fin.sum_univ_two]
  · have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℝ) / 4 - 1 / 2 < 0)
    simpa using h

/-- Off-diagonal entries of the two-dimensional matrix exchanging the basis vectors. -/
def swapEntries : UpperEntries 2 :=
  fun ij => if ij.1.1 = ij.1.2 then 0 else 1

private theorem mulVec_swapEntries_zero (u : Fin 2 → ℝ) :
    (symmetricFill swapEntries).mulVec u 0 = u 1 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapEntries, symmetricFill]

private theorem mulVec_swapEntries_one (u : Fin 2 → ℝ) :
    (symmetricFill swapEntries).mulVec u 1 = u 0 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapEntries, symmetricFill]

/-- The eigenvalue \(1\) of the swap matrix is in the test window. -/
theorem swap_has_unit_eigenpair :
    ∃ u : Fin 2 → ℝ, (symmetricFill swapEntries).mulVec u = (1 : ℝ) • u ∧
      (∑ i, u i ^ 2) = 1 := by
  refine ⟨fun _ => (Real.sqrt 2)⁻¹, ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [mulVec_swapEntries_zero]
    · simp [mulVec_swapEntries_one]
  · have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    simp only [Fin.sum_univ_two, inv_pow, hs]
    norm_num

/-- The same `eigenvectors12` failure event excludes a matrix with a unit eigenpair in the window. -/
theorem swap_not_delocalizationFailure :
    swapEntries ∉ delocalizationFailure (Icc (1 : ℝ) 1) (1 / 4) := by
  intro he
  rcases he with ⟨eig, u, hEig, heig, hnorm, i, hlarge⟩
  have hEig1 : eig = 1 := le_antisymm hEig.2 hEig.1
  subst eig
  have heq := congrFun heig 0
  simp only [mulVec_swapEntries_zero, one_smul] at heq
  rw [Fin.sum_univ_two, heq] at hnorm
  have hi : u i = u 0 := by
    fin_cases i
    · rfl
    · exact heq
  have hsmall : |u 0| = Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    nlinarith
  have hpow : Real.sqrt (1 / 2) = Real.rpow 2 (-(1 / 2)) := by
    change Real.sqrt (1 / 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : Real.rpow (2 : ℝ) (- (1 / 2)) ≤ Real.rpow 2 ((1 / 4) - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hi, hsmall, hpow] at hlarge
  exact not_lt_of_ge hle hlarge


/-- Deterministic laws of scalar matrices at the specified sizes. -/
def scalarSequence (value : ℕ → ℝ) (n : ℕ) : Measure (UpperEntries n) :=
  Measure.dirac (scalarEntries n (value n))

private theorem correlation_scalarSequence (value : ℕ → ℝ) (n : ℕ) :
    correlation (scalarSequence value n) 1 =
      (n : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 => value n) := by
  classical
  unfold correlation scalarSequence
  simp [eigenvalue_scalarEntries, Nat.cast_smul_eq_nsmul]

private def checkBump : ContDiffBump (0 : Fin 1 → ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem checkBump_zero : checkBump (0 : Fin 1 → ℝ) = 1 :=
  checkBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [checkBump]))

private theorem checkBump_three : checkBump (fun _ => 3) = 0 := by
  apply checkBump.zero_of_le_dist
  have h := norm_le_pi_norm (fun _ : Fin 1 => (3 : ℝ)) 0
  change (2 : ℝ) ≤ dist (fun _ : Fin 1 => (3 : ℝ)) 0
  rw [dist_zero_right]
  exact (by norm_num : (2 : ℝ) ≤ ‖(3 : ℝ)‖).trans h

private def farScalar (n : ℕ) : ℝ := 3 / ((n : ℝ) * semicircleDensity 0)

private theorem farScalar_unfolded (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * semicircleDensity 0 * farScalar n = 3 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have denom_ne : (n : ℝ) * semicircleDensity 0 ≠ 0 :=
    (mul_pos hn' semicircleDensity_zero_pos).ne'
  unfold farScalar
  field_simp [semicircleDensity_zero_pos.ne']

private theorem scalar_bump_integral (value : ℕ → ℝ) (n : ℕ) :
    (∫ a, checkBump (fun i => (n : ℝ) * semicircleDensity 0 * (a i - 0))
      ∂(correlation (scalarSequence value n) 1)) =
        (n : ℝ) * checkBump (fun _ => (n : ℝ) * semicircleDensity 0 * value n) := by
  rw [correlation_scalarSequence, integral_smul_measure, integral_dirac]
  simp

/-- At least one deterministic scalar sequence fails the fixed-energy universality test.
The two candidates are zero and the scalar matrix whose unfolded spectrum equals three. -/
theorem deterministic_not_fixedEnergyUniversal :
    ∃ value : ℕ → ℝ,
      ¬ FixedEnergyUniversal (scalarSequence value) (fun _ => semicircleDensity) 0 := by
  by_cases hzero : FixedEnergyUniversal (scalarSequence (fun _ => 0)) (fun _ => semicircleDensity) 0
  · refine ⟨farScalar, ?_⟩
    intro hfar
    have hz := hzero.2 1 one_pos checkBump checkBump.contDiff checkBump.hasCompactSupport
    have hf := hfar.2 1 one_pos checkBump checkBump.contDiff checkBump.hasCompactSupport
    have hd := hz.sub hf
    rw [sub_self] at hd
    have hsmall := Metric.tendsto_nhds.1 hd 1 zero_lt_one
    obtain ⟨n, hnear, hn⟩ := (hsmall.and (eventually_ge_atTop (1 : ℕ))).exists
    rw [scalar_bump_integral, scalar_bump_integral, farScalar_unfolded n hn,
      checkBump_three] at hnear
    simp only [mul_zero] at hnear
    have hcz : checkBump (fun _ => (0 : ℝ)) = 1 := checkBump_zero
    rw [hcz, mul_one, sub_sub_sub_cancel_right, sub_zero, dist_zero_right,
      Real.norm_natCast] at hnear
    exact (not_lt_of_ge (by exact_mod_cast hn : (1 : ℝ) ≤ n)) hnear
  · exact ⟨fun _ => 0, hzero⟩


private def diagZero : UpperIndex 2 := ⟨(0, 0), le_rfl⟩
private def diagOne : UpperIndex 2 := ⟨(1, 1), le_rfl⟩
private def offDiag : UpperIndex 2 := ⟨(0, 1), by decide⟩

private theorem mulVec_two_zero (x : UpperEntries 2) (u : Fin 2 → ℝ) :
    (symmetricFill x).mulVec u 0 = x diagZero * u 0 + x offDiag * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symmetricFill, diagZero, offDiag]

private theorem mulVec_two_one (x : UpperEntries 2) (u : Fin 2 → ℝ) :
    (symmetricFill x).mulVec u 1 = x offDiag * u 0 + x diagOne * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symmetricFill, diagOne, offDiag]

private theorem goe_two_box_pos (S : UpperIndex 2 → Set ℝ)
    (hS : ∀ i, IsOpen (S i)) (hn : ∀ i, (S i).Nonempty) :
    0 < goe 2 (Set.pi univ S) := by
  classical
  let v (i : UpperIndex 2) : NNReal :=
    ⟨(if i.1.1 = i.1.2 then 2 else 1) / (2 : ℝ), by positivity⟩
  let μ (i : UpperIndex 2) : Measure ℝ := ProbabilityTheory.gaussianReal 0 (v i)
  have hμ (i : UpperIndex 2) : IsProbabilityMeasure (μ i) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (v i)
  have hs (i : UpperIndex 2) : SigmaFinite (μ i) := inferInstance
  change 0 < Measure.pi μ (Set.pi univ S)
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  have hv : v i ≠ 0 := by
    have hpos : (0 : ℝ) < (v i : ℝ) := by
      change 0 < (if i.1.1 = i.1.2 then (2 : ℝ) else 1) / 2
      split <;> norm_num
    exact fun h => hpos.ne' (by rw [h]; rfl)
  intro hz
  have hVolume := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv hz
  exact ((hS i).measure_pos volume (hn i)).ne' hVolume

private theorem small_entries_not_failure (x : UpperEntries 2)
    (hx : ∀ i, |x i| ≤ 1 / 4) :
    x ∉ delocalizationFailure (Icc (1 : ℝ) 3) (1 / 4) := by
  intro he
  rcases he with ⟨e, u, he, hu, hnorm, _, _⟩
  let M := max |u 0| |u 1|
  have hM : 0 < M := by
    by_contra! h
    have h₀ : u 0 = 0 := abs_eq_zero.mp
      (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _))
    have h₁ : u 1 = 0 := abs_eq_zero.mp
      (le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _))
    rw [Fin.sum_univ_two, h₀, h₁] at hnorm
    norm_num at hnorm
  have hrow (a b : ℝ) (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
      |a * u 0 + b * u 1| ≤ (1 / 2) * M := calc
    |a * u 0 + b * u 1| ≤ |a * u 0| + |b * u 1| := abs_add_le ..
    _ = |a| * |u 0| + |b| * |u 1| := by rw [abs_mul, abs_mul]
    _ ≤ (1 / 4) * M + (1 / 4) * M := add_le_add
      (mul_le_mul ha (le_max_left _ _) (abs_nonneg _) (by norm_num))
      (mul_le_mul hb (le_max_right _ _) (abs_nonneg _) (by norm_num))
    _ = (1 / 2) * M := by ring
  have he0 : 0 ≤ e := zero_le_one.trans he.1
  have h₀ := (congrArg abs (congrFun hu 0)).symm
  have h₁ := (congrArg abs (congrFun hu 1)).symm
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg he0, mulVec_two_zero] at h₀
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg he0, mulVec_two_one] at h₁
  have hBound : e * M ≤ (1 / 2) * M := by
    dsimp [M]
    rw [mul_max_of_nonneg _ _ he0]
    exact max_le (h₀.trans_le (hrow _ _ (hx _) (hx _)))
      (h₁.trans_le (hrow _ _ (hx _) (hx _)))
  have heHalf := le_of_mul_le_mul_right hBound hM
  linarith [he.1]

/-- The complement of the failure event has positive probability under the two-dimensional GOE. -/
theorem goe_two_no_failure_pos :
    0 < goe 2 (delocalizationFailure (Icc (1 : ℝ) 3) (1 / 4))ᶜ := by
  let S : UpperIndex 2 → Set ℝ := fun _ => Ioo (- (1 / 4 : ℝ)) (1 / 4)
  have hBox := goe_two_box_pos S (fun _ => isOpen_Ioo) (fun _ => ⟨0, by norm_num [S]⟩)
  apply hBox.trans_le (measure_mono ?_)
  intro x hx
  apply small_entries_not_failure x
  intro i
  exact (abs_lt.2 ((Set.mem_pi.1 hx) i (mem_univ i))).le


private theorem threshold_two_lt :
    Real.rpow (2 : ℝ) (1 / 4 - 1 / 2) < 9 / 10 := by
  let t := Real.rpow (2 : ℝ) (1 / 4 - 1 / 2)
  have ht : t ^ (4 : ℕ) = 1 / 2 := by
    change ((2 : ℝ) ^ ((1 : ℝ) / 4 - 1 / 2)) ^ (4 : ℕ) = 1 / 2
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  change t < 9 / 10
  by_contra! h
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) h 4
  rw [ht] at hs
  norm_num at hs

private theorem separated_entries_failure (x : UpperEntries 2)
    (ha : |x diagZero| < 1 / 10) (hb : |x offDiag| < 1 / 10)
    (hd : x diagOne ∈ Ioo (3 / 2 : ℝ) 2) :
    x ∈ delocalizationFailure (Icc (1 : ℝ) 3) (1 / 4) := by
  let a := x diagZero
  let b := x offDiag
  let d := x diagOne
  change |a| < 1 / 10 at ha
  change |b| < 1 / 10 at hb
  change 3 / 2 < d ∧ d < 2 at hd
  have hda : 1 < d - a := by linarith [(abs_lt.1 ha).2, hd.1]
  have hbSq : b ^ 2 < 1 / 100 := by
    have hprod := mul_pos (sub_pos.mpr hb) (by positivity : 0 < 1 / 10 + |b|)
    nlinarith [sq_abs b]
  let s := Real.sqrt ((d-a)^2 + 4 * b^2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (d-a)^2 + 4*b^2 := Real.sq_sqrt (by positivity)
  have hsLower : d - a ≤ s := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by linarith : 0 < (d-a)+s)
    nlinarith [sq_nonneg b]
  have hsUpper : s ≤ d-a + 1 / 4 := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by linarith : 0 < s + (d-a+1/4))
    nlinarith
  let e := (a+d+s)/2
  have heD : d ≤ e := by dsimp [e]; linarith
  have heUpper : e ≤ 3 := by dsimp [e]; linarith [hd.2]
  have heA : 1 < e-a := by linarith
  have hEig : e ∈ Icc (1 : ℝ) 3 := ⟨by linarith [hd.1], heUpper⟩
  have hPoly : (e-a)*(e-d)=b^2 := by
    have h := calc
      4*(e-a)*(e-d) = s^2-(d-a)^2 := by dsimp [e]; ring
      _ = 4*b^2 := by rw [hs2]; ring
    linarith
  let L := Real.sqrt (b^2+(e-a)^2)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hLsq : L^2 = b^2+(e-a)^2 := Real.sq_sqrt (by positivity)
  have hLupper : L < (10 / 9) * (e-a) := by
    by_contra! h
    have hcompare := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ L+(10/9)*(e-a))
    have hSq := mul_pos (by linarith : 0 < e-a-1) (by linarith : 0 < e-a+1)
    nlinarith
  let u : Fin 2 → ℝ := fun i => if i = 0 then b/L else (e-a)/L
  refine ⟨e, u, hEig, ?_, ?_, 1, ?_⟩
  · funext i
    fin_cases i
    · change (symmetricFill x).mulVec u 0 = (e • u) 0
      rw [mulVec_two_zero]
      change a*(b/L) + b*((e-a)/L) = e*(b/L)
      ring
    · change (symmetricFill x).mulVec u 1 = (e • u) 1
      rw [mulVec_two_one]
      change b*(b/L) + d*((e-a)/L) = e*((e-a)/L)
      field_simp
      nlinarith
  · rw [Fin.sum_univ_two]
    change (b/L)^2+((e-a)/L)^2 = 1
    rw [div_pow, div_pow, ← add_div, ← hLsq, div_self (pow_ne_zero _ hL.ne')]
  · have hbig : (9 / 10 : ℝ) < (e-a)/L := (lt_div_iff₀ hL).2 (by linarith)
    have hcast : (↑(2 : ℕ) : ℝ) = 2 := by norm_num
    change Real.rpow (↑(2 : ℕ) : ℝ) (1 / 4 - 1 / 2) < |(e-a)/L|
    rw [hcast, abs_of_pos (div_pos (by linarith) hL)]
    exact threshold_two_lt.trans hbig

/-- The two-dimensional GOE also assigns positive probability to a failure in the same window. -/
theorem goe_two_failure_pos :
    0 < goe 2 (delocalizationFailure (Icc (1 : ℝ) 3) (1 / 4)) := by
  classical
  let S : UpperIndex 2 → Set ℝ := fun i =>
    if i = diagOne then Ioo (3 / 2) 2 else Ioo (- (1 / 10)) (1 / 10)
  have hS (i : UpperIndex 2) : IsOpen (S i) := by
    dsimp [S]
    split <;> exact isOpen_Ioo
  have hN (i : UpperIndex 2) : (S i).Nonempty := by
    dsimp [S]
    split
    · exact ⟨7 / 4, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  apply (goe_two_box_pos S hS hN).trans_le (measure_mono ?_)
  intro x hx
  have hx0 := Set.mem_pi.1 hx diagZero (mem_univ _)
  have hxoff := Set.mem_pi.1 hx offDiag (mem_univ _)
  have hx1 := Set.mem_pi.1 hx diagOne (mem_univ _)
  apply separated_entries_failure
  · apply abs_lt.2
    simpa only [S, ite_eq_right (show diagZero ≠ diagOne by decide), mem_Ioo] using hx0
  · apply abs_lt.2
    simpa only [S, ite_eq_right (show offDiag ≠ diagOne by decide), mem_Ioo] using hxoff
  · simpa [S] using hx1

/-- The deterministic spectral estimate used for `eigenvectors12` and `eigenvectors02`
accepts any real unit eigenvector, including a vector from a multiple eigenspace. -/
theorem spectral_coordinate_expected :
    ∀ {n : ℕ} (x : UpperEntries n) (i : Fin n) (eigen η : ℝ) (u : Fin n → ℝ),
      0 < η → (symmetricFill x).mulVec u = eigen • u → (∑ j, u j ^ 2) = 1 →
      |u i| ^ 2 ≤ η * (diagonalResolvent x i eigen η).im := by
  intro n x i eigen η u hη hu hunit
  simpa only [sq_abs] using eigenvector_sq_le_im_diagonalResolvent x eigen η hη u hu hunit i

/-- The `correlation` construction keeps the two ordered pairs in a matrix with
two equal eigenvalues. -/
theorem two_ordered_coincident_tuples :
    (∫ _ : Fin 2 → ℝ, (1 : ℝ) ∂(correlation (Measure.dirac (scalarEntries 2 0)) 2)) = 2 := by
  rw [integral_correlation _ (fun _ => (1 : ℝ)) measurable_const (M := 1) (by simp)]
  simp [Fintype.card_embedding_eq]

/-- `psi`: when the required unique sector root exists, the selected value solves
the exact equation on the closed sector. -/
theorem fixedPoint_selects_sector_root (α : ℝ) (z : ℂ)
    (h : ∃! w, sector (α / 2) w ∧ phi α z w = w) :
    sector (α / 2) (fixedPoint α z) ∧ phi α z (fixedPoint α z) = fixedPoint α z := by
  unfold fixedPoint
  rw [dite_eq_left h]
  exact Classical.choose_spec h.exists

/-- The boundary-value definition after `stieltjespsi` selects a limit whenever
one exists, with the limit taken from positive heights. -/
theorem density_selects_boundary (α E : ℝ)
    (h : ∃ r : ℝ, Tendsto
      (fun η : ℝ => (stieltjes α ((E : ℂ) + Complex.I * (η : ℂ))).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r)) :
    Tendsto (fun η : ℝ => (stieltjes α ((E : ℂ) + Complex.I * (η : ℂ))).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (density α E)) := by
  unfold density
  rw [dite_eq_left h]
  exact Classical.choose_spec h

end LevyProbe.StatementChecks
