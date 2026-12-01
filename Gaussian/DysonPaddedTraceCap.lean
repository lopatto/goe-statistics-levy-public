module

public import Gaussian.DysonPaddedTracePathSupport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual padded path starts and their Brownian displacement fit one polynomial support. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The polynomial displacement and initial ghost cap imply the support
scale used in the cumulative-distribution comparison. -/
theorem abs_dysonPaddedTrace_le_of_displacement {M A x y : ℝ} (hM : 3 ≤ M) (hA : 3 ≤ A)
    (hInit : |x| ≤ 4*M^A) (hMove : |y-x| ≤ 8*M^3) :
    |y| ≤ M^(A+3) := by
  have hM₀ : 0 < M := (by norm_num : (0:ℝ)<3).trans_le hM
  have hM₁ : 1 ≤ M := (by norm_num : (1:ℝ)≤3).trans hM
  have hA' : M^3 ≤ M^A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM₁ (by exact_mod_cast hA)
  have hPow : 12 ≤ M^3 := calc
    _ ≤ (3:ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hM _
  have h := abs_sub_le y x (0:ℝ)
  simp only [sub_zero] at h
  calc
    _ ≤ 8*M^3+4*M^A := h.trans (add_le_add hMove hInit)
    _ ≤ 8*M^A+4*M^A := add_le_add_left (mul_le_mul_of_nonneg_left hA' (by norm_num)) _
    _ = 12*M^A := by ring
    _ ≤ M^3*M^A := mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = _ := by
      rw [Real.rpow_add hM₀,show M^(3:ℝ)=M^(3:ℕ) from Real.rpow_natCast M 3]
      ring

namespace DysonPaddedPairWindow

/-- The measured path bound can be intersected with any measured starting
event, retaining every original property on the enlarged carrier. -/
theorem eventually_normalizedTraceTrack_good_support (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q 1 center outer gap d) (e : Bool → ℝ)
    {H : ℝ} (hH : 3 ≤ H) (good : Set (Ω × DysonPaddedBrownianSamples n))
    (_hf : MeasurableSet good),
    let M := ((2*n+1:ℕ):ℝ)
    let X := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e
    let D₀ (α : ℝ) (ω : Ω × DysonPaddedBrownianSamples n) :=
      affineSpectralPosition (X false ω) (X true ω-X false ω) α
    (P.prod Q).real goodᶜ ≤ M^(-(D+1)) →
    (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1, ∀ i, |D₀ α ω i| ≤ 4*M^H) →
    ∃ good' : Set (Ω × DysonPaddedBrownianSamples n), MeasurableSet good' ∧
      good' ⊆ good ∧ (P.prod Q).real good'ᶜ ≤ M^(-D) ∧
      ∀ ω ∈ good', ∀ α ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) (1/4),
        Monotone (R.normalizedTraceTrack e ω α s) ∧
        ∀ i, |R.normalizedTraceTrack e ω α s i| ≤ M^(H+3) := by
  filter_upwards [eventually_normalizedTraceTrack_polynomialSupport (D+1),
    eventually_ge_atTop (1:ℕ)] with n hPath hn
  intro Ω _ P Q _ _ center outer gap d R e H hH good hGood M X D₀ hProb hInit
  obtain ⟨path,hPathM,hPathP,hMotion⟩ := hPath R e
  let good' := good∩path
  have hM : 3 ≤ M := by unfold M; exact_mod_cast (by omega : 3 ≤ 2*n+1)
  have hM₀ : 0 < M := (by norm_num : (0:ℝ)<3).trans_le hM
  have hP : (P.prod Q).real good'ᶜ ≤ M^(-D) := by
    change (P.prod Q).real (good∩path)ᶜ ≤ _
    rw [compl_inter]
    refine ((measureReal_union_le _ _).trans (add_le_add hProb hPathP)).trans ?_
    rw [show -(D+1)=(-D)-1 by ring,Real.rpow_sub hM₀,Real.rpow_one,← add_div,div_le_iff₀ hM₀]
    linarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ M^(-D) by positivity),
      show 0 ≤ M^(-D) by positivity]
  refine ⟨good',hGood.inter hPathM,inter_subset_left,hP,?_⟩
  intro ω hω α hα s hs
  have h := hMotion ω hω.2 α hα s hs
  exact ⟨h.1,fun i => abs_dysonPaddedTrace_le_of_displacement hM hH
    (hInit ω hω.1 α hα i) (h.2 i)⟩

end DysonPaddedPairWindow

end LevyProbe
