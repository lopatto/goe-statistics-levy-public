module

public import Gaussian.GOECenter
public import Gaussian.Subordination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The deterministic recentering and diagonalization in the Gaussian-flow reduction. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix Topology

namespace LevyProbe

/-- `universalityperturbation2`: ordered eigenvalues of the start translated to zero. -/
def centeredDiagonalEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) : UpperEntries n :=
  diagonalEntries (eigenvalue (centeredEntries E x))

/-- `mn`: diagonalization preserves the normalized resolvent trace at every spectral parameter. -/
theorem traceResolvent_diagonalEigenvalues {n : ℕ} (x : UpperEntries n) (u η : ℝ) :
    traceResolvent (diagonalEntries (eigenvalue x)) u η = traceResolvent x u η := by
  let U := (symmetricFill_isHermitian x).eigenvectorUnitary
  let d := diagonalEntries (eigenvalue x)
  calc
    traceResolvent d u η = traceResolvent (orthogonalConjugation U d) u η := by
      rw [traceResolvent_eq_stieltjesVector, traceResolvent_eq_stieltjesVector]
      rw [show eigenvalue (orthogonalConjugation U d) = eigenvalue d from
        funext (eigenvalue_orthogonalConjugation U d)]
    _ = traceResolvent x u η := congrArg (fun a => traceResolvent a u η)
      (orthogonalConjugation_diagonalEigenvalues x)

/-- `mn`: moving the start by a scalar moves the real part of the spectral parameter. -/
theorem traceResolvent_centeredEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) (u η : ℝ) :
    traceResolvent (centeredEntries E x) u η = traceResolvent x (u + E) η := by
  rw [traceResolvent_eq_stieltjesVector, traceResolvent_eq_stieltjesVector]
  unfold stieltjesVector
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigenvalue_centeredEntries]
  push_cast
  congr 1
  ring

/-- `universalityperturbation2`: the diagonal centered start has the shifted original trace. -/
theorem traceResolvent_centeredDiagonalEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) (u η : ℝ) :
    traceResolvent (centeredDiagonalEntries E x) u η = traceResolvent x (u + E) η := by
  rw [centeredDiagonalEntries, traceResolvent_diagonalEigenvalues, traceResolvent_centeredEntries]

/-- `mgi`: centering and diagonalization commute with the finite scalar subordination equation. -/
theorem freeStieltjes_centeredDiagonalEntries {n : ℕ}
    (E : ℝ) (x : UpperEntries n) (s u η : ℝ) :
    freeStieltjes (centeredDiagonalEntries E x) s u η = freeStieltjes x s (u + E) η := by
  have hP : SubordinationAt (centeredDiagonalEntries E x) s u η =
      SubordinationAt x s (u + E) η := by
    funext m
    unfold SubordinationAt
    rw [traceResolvent_centeredDiagonalEntries, add_right_comm]
  classical
  let select (P : ℂ → Prop) : ℂ := if h : ∃! m, P m then Classical.choose h.exists else 0
  change select _ = select _
  exact congrArg select hP

/-- `universalityperturbation2`: the unfolding at zero is the original unfolding at `E`. -/
theorem freeDensity_centeredDiagonalEntries {n : ℕ}
    (E : ℝ) (x : UpperEntries n) (s u : ℝ) :
    freeDensity (centeredDiagonalEntries E x) s u = freeDensity x s (u + E) := by
  classical
  let select (m : ℝ → ℂ) : ℝ :=
    if h : ∃ d : ℝ, Tendsto (fun η => (m η).im / Real.pi) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 d)
    then Classical.choose h else 0
  change select _ = select _
  exact congrArg select (funext (freeStieltjes_centeredDiagonalEntries E x s u))

/-- `universalityperturbation2`: compare Gaussian-flow factorial integrals in the same coordinates. -/
theorem integral_correlation_gaussianFrom_centeredDiagonalEntries {n k : ℕ}
    (x : UpperEntries n) (E s scale : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    (∫ a, F (fun i => scale * a i) ∂(correlation (gaussianFrom (centeredDiagonalEntries E x) s) k)) =
      ∫ a, F (fun i => scale * (a i - E)) ∂(correlation (gaussianFrom x s) k) := by
  rw [centeredDiagonalEntries, correlation_gaussianFrom_diagonalEigenvalues,
    ← gaussianFrom_map_centeredEntries, correlation_map_centeredEntries]
  have hshift : Measurable (fun a : Fin k → ℝ => fun i => a i - E) := by fun_prop
  have htest : Continuous (fun a : Fin k → ℝ => F (fun i => scale * a i)) := by fun_prop
  exact integral_map hshift.aemeasurable htest.aestronglyMeasurable

/-- The scalar Poisson profiles at two positive heights differ by at most the ratio of heights. -/
private theorem poissonProfile_height {h η : ℝ} (hh : 0 < h) (hhη : h ≤ η) (a : ℝ) :
    h / η * (h / (a ^ 2 + h ^ 2)) ≤ η / (a ^ 2 + η ^ 2) ∧
      η / (a ^ 2 + η ^ 2) ≤ η / h * (h / (a ^ 2 + h ^ 2)) := by
  have hη := hh.trans_le hhη
  have hd₁ : 0 < a ^ 2 + h ^ 2 := by positivity
  have hd₂ : 0 < a ^ 2 + η ^ 2 := by positivity
  have hsq : h ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hh.le hhη 2
  have hr : h ^ 2 / (a ^ 2 + h ^ 2) ≤ η ^ 2 / (a ^ 2 + η ^ 2) := by
    apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]
  constructor
  · calc
      h / η * (h / (a ^ 2 + h ^ 2)) = (h ^ 2 / (a ^ 2 + h ^ 2)) / η := by ring
      _ ≤ (η ^ 2 / (a ^ 2 + η ^ 2)) / η := div_le_div_of_nonneg_right hr hη.le
      _ = η / (a ^ 2 + η ^ 2) := by field_simp
  · calc
      η / (a ^ 2 + η ^ 2) ≤ η / (a ^ 2 + h ^ 2) :=
        div_le_div_of_nonneg_left hη.le hd₁ (add_le_add le_rfl hsq)
      _ = η / h * (h / (a ^ 2 + h ^ 2)) := by field_simp

/-- `eta0rregular`: Poisson comparison extends the two-sided trace bounds to higher heights. -/
theorem traceResolvent_im_height {n : ℕ} (x : UpperEntries n) (E : ℝ)
    {h η : ℝ} (hh : 0 < h) (hhη : h ≤ η) :
    h / η * (traceResolvent x E h).im ≤ (traceResolvent x E η).im ∧
      (traceResolvent x E η).im ≤ η / h * (traceResolvent x E h).im := by
  simp only [traceResolvent_im_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  constructor <;>
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n) <;>
    apply Finset.sum_le_sum
  · intro j _
    simpa only [← mul_div_assoc] using (poissonProfile_height hh hhη (eigenvalue x j - E)).1
  · intro j _
    simpa only [← mul_div_assoc] using (poissonProfile_height hh hhη (eigenvalue x j - E)).2

/-- `eta0rregular`: centering increases the Euclidean operator norm by at most `|E|`. -/
theorem norm_symmetricFill_centeredDiagonalEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill (centeredDiagonalEntries E x))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ + |E| := by
  classical
  let y := centeredEntries E x
  let U := (symmetricFill_isHermitian y).eigenvectorUnitary
  have hnorm := norm_symmetricFill_orthogonalConjugation U (diagonalEntries (eigenvalue y))
  change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (symmetricFill (orthogonalConjugation U (diagonalEntries (eigenvalue y))))‖ =
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill (centeredDiagonalEntries E x))‖ at hnorm
  rw [show orthogonalConjugation U (diagonalEntries (eigenvalue y)) = y from
    orthogonalConjugation_diagonalEigenvalues y] at hnorm
  rw [← hnorm, show y = centeredEntries E x from rfl, symmetricFill_centeredEntries]
  have hscalar : Matrix.scalar (Fin n) E = E • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hscalar, map_sub, map_smul, map_one]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg E) ContinuousLinearMap.norm_id_le

/-- `eta0rregular`: write regularity in the centered diagonal coordinates and extend the height cap. -/
theorem regularAt_centeredDiagonalEntries {n : ℕ} {E r low high high' A B : ℝ}
    {x : UpperEntries n} (hreg : RegularAt x E r low high A) (hn : 1 + |E| ≤ (n : ℝ))
    (hhigh : 0 < high) (hhigh' : 0 < high') (hlow : low ≤ high)
    (hBA : A + 1 ≤ B) (hheight : high' / high * A ≤ B) :
    RegularAt (centeredDiagonalEntries E x) 0 r low high' B := by
  rcases hreg with ⟨hA, hnorm, htrace⟩
  have hApos := zero_lt_one.trans hA
  have hB : 1 < B := by linarith
  have hBpos := zero_lt_one.trans hB
  have hn₁ : 1 ≤ (n : ℝ) := by linarith [abs_nonneg E]
  have hn₀ := zero_lt_one.trans_le hn₁
  have hnormScale : Real.rpow n A + |E| ≤ Real.rpow n (A + 1) := by
    change (n : ℝ) ^ A + |E| ≤ (n : ℝ) ^ (A + 1)
    rw [Real.rpow_add hn₀, Real.rpow_one]
    have hpow : 1 ≤ (n : ℝ) ^ A := Real.one_le_rpow hn₁ hApos.le
    have hsize : |E| ≤ ((n : ℝ) - 1) * (n : ℝ) ^ A :=
      (show |E| ≤ (n : ℝ) - 1 by linarith).trans
        (le_mul_of_one_le_right (sub_nonneg.mpr hn₁) hpow)
    calc
      (n : ℝ) ^ A + |E| ≤ (n : ℝ) ^ A + ((n : ℝ) - 1) * (n : ℝ) ^ A :=
        add_le_add le_rfl hsize
      _ = (n : ℝ) ^ A * (n : ℝ) := by ring
  refine ⟨hB, ?_, ?_⟩
  · exact (norm_symmetricFill_centeredDiagonalEntries E x).trans
      ((add_le_add hnorm le_rfl).trans
        (hnormScale.trans (Real.rpow_le_rpow_of_exponent_le hn₁ hBA)))
  · intro u η hrect
    rcases hrect with ⟨hu, hη, hηlow, hηhigh⟩
    have huE : u + E ∈ Icc (E - r) (E + r) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [traceResolvent_centeredDiagonalEntries]
    by_cases hη' : η ≤ high
    · obtain ⟨hl, hh⟩ := htrace (u + E) η ⟨huE, hη, hηlow, hη'⟩
      have hAB : A ≤ B := by linarith
      exact ⟨(one_div_le_one_div_of_le hApos hAB).trans_lt hl, hh.trans hAB⟩
    · obtain ⟨hl, hh⟩ := htrace (u + E) high ⟨huE, hhigh, hlow, le_rfl⟩
      obtain ⟨hcompareL, hcompareU⟩ := traceResolvent_im_height x (u + E) hhigh (le_of_not_ge hη')
      have hratioL : high / high' ≤ high / η := div_le_div_of_nonneg_left hhigh.le hη hηhigh
      have hratioU : η / high ≤ high' / high := div_le_div_of_nonneg_right hηhigh hhigh.le
      have htracePos : 0 < (traceResolvent x (u + E) high).im :=
        (div_pos zero_lt_one hApos).trans hl
      have hL : 1 / B ≤ high / high' * (1 / A) := by
        apply (div_le_iff₀ hBpos).2
        calc
          1 = (high / high' * (1 / A)) * (high' / high * A) := by field_simp
          _ ≤ (high / high' * (1 / A)) * B :=
            mul_le_mul_of_nonneg_left hheight (by positivity)
      constructor
      · calc
          1 / B ≤ high / high' * (1 / A) := hL
          _ < high / high' * (traceResolvent x (u + E) high).im :=
            mul_lt_mul_of_pos_left hl (div_pos hhigh hhigh')
          _ ≤ high / η * (traceResolvent x (u + E) high).im :=
            mul_le_mul_of_nonneg_right hratioL htracePos.le
          _ ≤ (traceResolvent x (u + E) η).im := hcompareL
      · calc
          (traceResolvent x (u + E) η).im ≤ η / high * (traceResolvent x (u + E) high).im :=
            hcompareU
          _ ≤ high' / high * A := mul_le_mul hratioU hh htracePos.le (div_nonneg hhigh'.le hhigh.le)
          _ ≤ B := hheight

/-- `universalityperturbation2`: the original finite start reduces to the centered
native Gaussian-flow comparison using GOE conjugation invariance. -/
theorem generalGaussianFlow_of_gaussianFlowAtZero (h : GaussianFlowAtZero) : GeneralGaussianFlow := by
  intro x E δ high A η₀ r s hδ hδ₁ hhigh hA hconditions k hk F hF hsupp
  let B := A * (1 + 10 / high) + 1
  have hApos := zero_lt_one.trans hA
  have hnonneg : 0 ≤ A * (10 / high) := by positivity
  have hBA : A + 1 ≤ B := by dsimp [B]; linarith [mul_add A 1 (10 / high)]
  have hheight : 10 / high * A ≤ B := by
    dsimp [B]
    nlinarith [mul_add A 1 (10 / high)]
  have hB : 1 < B := by linarith
  have hE : ∀ᶠ n : ℕ in atTop, 1 + |E| ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.rpow n (-δ) < high :=
    ((tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually (eventually_lt_nhds hhigh)
  have hreg : ∀ᶠ n : ℕ in atTop,
      (∀ i j, i ≠ j → symmetricFill (centeredDiagonalEntries E (x n)) i j = 0) ∧
      Real.rpow n (δ - 1) ≤ η₀ n ∧ η₀ n ≤ Real.rpow n (-δ) ∧
      0 < r n ∧ r n ≤ Real.rpow n (-δ) ∧
      RegularAt (centeredDiagonalEntries E (x n)) 0 (r n) (η₀ n) 10 B ∧
      Real.rpow n δ * η₀ n ≤ s n ∧ s n ≤ Real.rpow n (-δ) * (r n) ^ 2 := by
    filter_upwards [hconditions, hE, hsmall] with n hn hEn hsmalln
    rcases hn with ⟨hr, hrupper, hηlower, hηupper, hrgn, hslower, hsupper⟩
    have hn₁ : 1 ≤ (n : ℝ) := by linarith [abs_nonneg E]
    have hηpow : Real.rpow n (-2 * δ) ≤ Real.rpow n (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
    have hr₁ : r n ≤ 1 := hrupper.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith))
    have hη₀ : η₀ n ≤ Real.rpow n (-δ) :=
      hηupper.le.trans ((mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (by nlinarith [sq_nonneg (r n - 1)] : (r n) ^ 2 ≤ 1)).trans hηpow)
    refine ⟨?_, hηlower.le, hη₀, hr, hrupper.le, ?_, hslower.le, hsupper.le⟩
    · intro i j hij
      rw [centeredDiagonalEntries, symmetricFill_diagonalEntries, Matrix.diagonal_apply_ne _ hij]
    · exact regularAt_centeredDiagonalEntries hrgn hEn hhigh (by norm_num)
        (hη₀.trans hsmalln.le) hBA hheight
  have hc := (h (fun n => centeredDiagonalEntries E (x n)) δ B η₀ r s hδ hδ₁ hB hreg).2
    k hk F hF hsupp
  apply hc.congr'
  filter_upwards [] with n
  rw [freeDensity_centeredDiagonalEntries, zero_add,
    integral_correlation_gaussianFrom_centeredDiagonalEntries _ _ _ _ _ hF.continuous]

end LevyProbe
