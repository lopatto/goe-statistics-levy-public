module

public import Gaussian.ShortRangeGaussianGridExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Chernoff bounds for the Gaussian comparison-energy grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem measure_shortRangeGaussianGridSignedTail_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (m : ℕ) (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P)
    {V threshold sign : ℝ} (hV : 0 < V) (hThreshold : 0 < threshold) (hSign : sign^2 = 1)
    (hBracket : ∀ ω, shortRangeGaussianGridBracket variance coeff m ω ≤ V) :
    P {ω | threshold ≤ sign*shortRangeGaussianGridSum coeff noise m ω} ≤
      ENNReal.ofReal (Real.exp (-threshold^2/(2*V))) := by
  let q := threshold/V
  let e := threshold^2/(2*V)
  let θ := sign*q
  let Z := shortRangeGaussianGridExp variance coeff noise θ m
  let level := ENNReal.ofReal (Real.exp e)
  have hQ : 0 < q := div_pos hThreshold hV
  have hθ : θ^2 = q^2 := by rw [show θ = sign*q from rfl,mul_pow,hSign,one_mul]
  have he : e = q*threshold-q^2/2*V := by
    dsimp only [e,q]
    field_simp [hV.ne']
    ring
  have hZ : Measurable Z := (measurable_shortRangeGaussianGridExp variance coeff noise θ m
    (fun j _ => hCoeff j) (fun j _ => hNoise j)).mono (ℱ.le m) le_rfl
  have hIncl : {ω | threshold ≤ sign*shortRangeGaussianGridSum coeff noise m ω} ⊆ {ω | level ≤ Z ω} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hLinear := mul_le_mul_of_nonneg_left hω hQ.le
    have hVar := mul_le_mul_of_nonneg_left (hBracket ω) (by positivity : 0 ≤ q^2/2)
    change e ≤ θ*shortRangeGaussianGridSum coeff noise m ω - θ^2/2*shortRangeGaussianGridBracket variance coeff m ω
    rw [he,hθ]
    change threshold ≤ sign*shortRangeGaussianGridSum coeff noise m ω at hω
    dsimp only [θ]
    nlinarith only [hLinear,hVar]
  have hMark := meas_ge_le_lintegral_div (μ := P) hZ.aemeasurable (ε := level)
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos e)) ENNReal.ofReal_ne_top
  rw [lintegral_shortRangeGaussianGridExp_eq_one ℱ variance coeff noise θ m hCoeff hNoise hLaw hFresh] at hMark
  refine (measure_mono hIncl).trans (hMark.trans_eq ?_)
  change (1:ℝ≥0∞)/ENNReal.ofReal (Real.exp e) = _
  rw [one_div,← ENNReal.ofReal_inv_of_pos (Real.exp_pos e),← Real.exp_neg]
  simp only [e,neg_div]

/-- `universalityperturbation2`: a predictable Gaussian sum has the two
Gaussian tails for any deterministic upper bound on its sampled bracket. -/
theorem measure_shortRangeGaussianGrid_abs_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (m : ℕ) (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P)
    {V threshold : ℝ} (hV : 0 < V) (hThreshold : 0 < threshold)
    (hBracket : ∀ ω, shortRangeGaussianGridBracket variance coeff m ω ≤ V) :
    P {ω | threshold ≤ |shortRangeGaussianGridSum coeff noise m ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-threshold^2/(2*V))) := by
  let S := shortRangeGaussianGridSum coeff noise m
  let positive : Set Ω := {ω | threshold ≤ (1:ℝ)*S ω}
  let negative : Set Ω := {ω | threshold ≤ (-1:ℝ)*S ω}
  have hPos := measure_shortRangeGaussianGridSignedTail_le ℱ variance coeff noise m hCoeff hNoise hLaw hFresh
    hV hThreshold (by norm_num : (1:ℝ)^2 = 1) hBracket
  have hNeg := measure_shortRangeGaussianGridSignedTail_le ℱ variance coeff noise m hCoeff hNoise hLaw hFresh
    hV hThreshold (by norm_num : (-1:ℝ)^2 = 1) hBracket
  have hUnion : {ω | threshold ≤ |S ω|} ⊆ positive ∪ negative := by
    intro ω hω
    change threshold ≤ |S ω| at hω
    by_cases h : 0 ≤ S ω
    · apply Or.inl
      change threshold ≤ (1:ℝ)*S ω
      simpa only [abs_of_nonneg h,one_mul] using hω
    · apply Or.inr
      change threshold ≤ (-1:ℝ)*S ω
      simpa only [abs_of_neg (lt_of_not_ge h),neg_one_mul] using hω
  exact ((measure_mono hUnion).trans (measure_union_le _ _)).trans ((add_le_add hPos hNeg).trans_eq (two_mul _).symm)

end LevyProbe
