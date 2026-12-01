module

public import Gaussian.DysonPaddedPairComparison

/-! Appendix C transports both centered gap observables through the common ranks.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace LevyProbe

/-- A fixed finite list of ranks, measured in scaled coordinates about a center. -/
def dysonRankGapVector {n : ℕ} {ι : Type*} (x : Fin n → ℝ) (center : Fin n)
    (rank : ι → Fin n) (scale : ℝ) : ι → ℝ :=
  fun i => scale*(x (rank i)-x center)

/-- Entrywise path agreement transfers every centered scaled gap simultaneously. -/
theorem norm_dysonRankGapVector_sub_le {n m : ℕ} {ι : Type*} [Fintype ι]
    {x : Fin n → ℝ} {y : Fin m → ℝ} (j : Fin n → Fin m)
    (center : Fin n) (rank : ι → Fin n) (scale : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, |y (j i)-x i| ≤ ε) :
    ‖dysonRankGapVector y (j center) (j ∘ rank) scale-dysonRankGapVector x center rank scale‖
      ≤ 2 * |scale| * ε := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change |scale*(y (j (rank i))-y (j center))-scale*(x (rank i)-x center)| ≤ _
  rw [← mul_sub,show y (j (rank i))-y (j center)-(x (rank i)-x center) =
    y (j (rank i))-x (rank i)-(y (j center)-x center) by ring,abs_mul]
  have hTri := (abs_sub_le (y (j (rank i))-x (rank i)) 0 (y (j center)-x center))
  rw [sub_zero,zero_sub,abs_neg] at hTri
  calc
    _ ≤ |scale| * (|y (j (rank i))-x (rank i)|+|y (j center)-x center|) :=
      mul_le_mul_of_nonneg_left hTri (abs_nonneg _)
    _ ≤ |scale| * (ε+ε) := mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (abs_nonneg _)
    _ = _ := by ring

namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q] {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

open scoped BigOperators

/-- Both arbitrary native center ranks can be compared through a single
enlarged central rank and a common set of relative gap offsets. At all
times the difference between the padded and native comparisons is bounded
by the explicit Appendix C error, outside the two position and ghost events. -/
theorem measureReal_gapVector_splice_gt_le (R : DysonPaddedPairWindow P Q T center outer gap d)
    (hT : 0 < T) {radius noise rough ε : ℝ}
    (hRadius : 1 ≤ radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer) (hNoise : 0 < noise)
    (hSmall : noise+T*(((n:ℝ)/((n+1:ℕ):ℝ))*(gap-2*radius)⁻¹) < radius)
    (hOuter : rough+radius < outer)
    (hError : T*(((2*n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*(outer-(rough+radius))⁻¹ ≤ ε)
    {ι : Type*} [Fintype ι] (rank : Bool → ι → Fin (n+1)) (scale : Bool → ℝ)
    (hOffset : ∀ i, ((rank true i).val:ℤ)-(center true).val =
      ((rank false i).val:ℤ)-(center false).val) :
    let A := P.prod Q
    let c := dysonPaddedRank (center true) (center true)
    let j := dysonPaddedRank (center true) ∘ rank true
    let yg (b : Bool) (p : Ω × DysonPaddedBrownianSamples n) (t : Icc (0:ℝ) (T:ℝ)) :=
      dysonRankGapVector (R.paddedEndpoint b p t) c j (scale b)
    let xg (b : Bool) (p : Ω × DysonPaddedBrownianSamples n) (t : Icc (0:ℝ) (T:ℝ)) :=
      dysonRankGapVector (R.nativePath b p t) (center b) (rank b) (scale b)
    A.real {p | ∃ t, 2*(|scale true|+|scale false|)*ε <
      ‖(yg true p t-yg false p t)-(xg true p t-xg false p t)‖} ≤
      (∑ b : Bool, A.real {p | ∃ t, rough < ‖R.nativePath b p t‖}) +
        4*(n:ℝ)*Real.exp (-(noise^2*((n+1:ℕ):ℝ)/(4*(T:ℝ)))) := by
  intro A c j yg xg
  let D := Ω × DysonPaddedBrownianSamples n
  let error := T*(((2*n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*(outer-(rough+radius))⁻¹
  have hε : 0 ≤ ε := (show 0 ≤ error by
    dsimp [error]; exact mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.mpr hOuter.le))).trans hError
  let bad (b : Bool) : Set D := {p | ∃ t k, error <
    |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|}
  have hCenter (b : Bool) : c = dysonPaddedRank (center b) (center b) :=
    dysonPaddedRank_eq_of_same_offset (by simp)
  have hRank (b : Bool) : j = dysonPaddedRank (center b) ∘ rank b := by
    funext i
    cases b
    · exact dysonPaddedRank_eq_of_same_offset (hOffset i)
    · rfl
  have hInc : {p | ∃ t, 2*(|scale true|+|scale false|)*ε <
      ‖(yg true p t-yg false p t)-(xg true p t-xg false p t)‖} ⊆ ⋃ b, bad b := by
    rintro p ⟨t,hBad⟩
    by_contra! hn
    have hEq (b : Bool) : ‖yg b p t-xg b p t‖ ≤ 2 * |scale b| * ε := by
      have hGood (k : Fin (n+1)) :
          |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k| ≤ ε :=
        (le_of_not_gt fun h => hn (mem_iUnion.2 ⟨b,t,k,h⟩)).trans hError
      dsimp only [yg,xg]
      rw [hCenter b,hRank b]
      exact norm_dysonRankGapVector_sub_le (dysonPaddedRank (center b)) _ _ _ hε hGood
    have hDecompose : (yg true p t-yg false p t)-(xg true p t-xg false p t) =
        (yg true p t-xg true p t)-(yg false p t-xg false p t) := by abel
    rw [hDecompose] at hBad
    have hLe := (norm_sub_le (yg true p t-xg true p t) (yg false p t-xg false p t)).trans
      (add_le_add (hEq true) (hEq false))
    linarith only [hBad,hLe]
  let tail := 2*(n:ℝ)*Real.exp (-(noise^2*((n+1:ℕ):ℝ)/(4*(T:ℝ))))
  calc
    _ ≤ A.real (⋃ b, bad b) := ENNReal.toReal_mono (measure_ne_top A _) (measure_mono hInc)
    _ ≤ ∑ b, A.real (bad b) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ b : Bool, (A.real {p | ∃ t, rough < ‖R.nativePath b p t‖}+tail) :=
      Finset.sum_le_sum fun b _ => R.measureReal_sub_native_gt_le hT b hRadius hGap hWide hNoise hSmall hOuter
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,
      nsmul_eq_mul,tail]; ring

end DysonPaddedPairWindow

end LevyProbe
