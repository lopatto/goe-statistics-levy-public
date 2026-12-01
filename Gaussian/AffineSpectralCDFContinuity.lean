module

public import Gaussian.AffineFreeCDFDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Joint continuity of the bounded logarithmic cumulative at positive height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

theorem continuous_integral_affineLogArgument_of_positive_height
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {a : P → ℝ} {w : P → ℂ} (ha : Continuous a) (hw : Continuous w)
    (hPos : ∀ p, 0 < (w p).im) :
    Continuous (fun p => ∫ x, affineLogArgument base speed (a p) (w p) x ∂μ) := by
  let g (p : ℝ × ℂ) := ∫ x, affineLogArgument base speed p.1 p.2 x ∂μ
  have hG (p : ℝ × ℂ) (hp : 0 < p.2.im) : ContinuousAt g p := by
    refine continuousAt_of_dominated (bound:=fun _ => Real.pi)
      (Eventually.of_forall fun b => (measurable_affineLogArgument hBase hSpeed b.1
        b.2).aestronglyMeasurable)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_) (integrable_const _) ?_
    · rw [affineLogArgument,Real.norm_eq_abs,Complex.log_im]
      exact Complex.abs_arg_le_pi _
    · apply ae_of_all
      intro x
      let u (b : ℝ × ℂ) := b.2-(affineSpectralPosition base speed b.1 x:ℂ)
      have hu : Continuous u := continuous_snd.sub (Complex.continuous_ofReal.comp (by
        unfold affineSpectralPosition
        exact continuous_const.add (continuous_fst.mul continuous_const)))
      have hSlit : u p ∈ Complex.slitPlane := by
        right
        simpa only [u,Complex.sub_im,Complex.ofReal_im,sub_zero] using hp.ne'
      have hLog : ContinuousAt (fun b => Complex.log (u b)) p :=
        (continuousAt_clog hSlit).comp hu.continuousAt
      exact Complex.continuous_im.continuousAt.comp hLog
  refine continuous_iff_continuousAt.2 fun p => ?_
  let pair (b : P) := (a b,w b)
  have hPair : ContinuousAt pair p := (ha.prodMk hw).continuousAt
  exact ContinuousAt.comp (f:=pair) (x:=p) (hG (pair p) (hPos p)) hPair

/-- The physical cumulative stays continuous when the label, time and argument
all vary. Its logarithmic term uses only the bounded imaginary part. -/
theorem continuous_affineFreeCDFAt_of_positive_height
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {a t : P → ℝ} {z m : P → ℂ}
    (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) (hm : Continuous m)
    (hPos : ∀ p, 0 < (z p+(t p:ℂ)*m p).im) :
    Continuous (fun p => affineFreeCDFAt μ base speed (t p) (a p) (z p) (m p)) := by
  have htC := Complex.continuous_ofReal.comp ht
  have hW : Continuous (fun p => z p+(t p:ℂ)*m p) := hz.add (htC.mul hm)
  have hi := continuous_integral_affineLogArgument_of_positive_height μ hBase hSpeed ha hW hPos
  have hq : Continuous (fun p => ((t p:ℂ)*(m p)^2/2).im) :=
    Complex.continuous_im.comp (((htC.mul (hm.pow 2)).div_const 2))
  exact continuous_const.sub ((hi.add hq).div_const Real.pi)

/-- Interior level curves are continuous for arbitrary parameter carriers. Only
continuity at fixed energies and strict monotonicity of each energy section enter. -/
theorem continuous_of_fixed_level_of_strictMono_sections
    {P : Type*} [TopologicalSpace P] {F : P → ℝ → ℝ} {E : P → ℝ} {lo hi rank : ℝ}
    (hRange : ∀ a, E a ∈ Ioo lo hi) (hStrict : ∀ a, StrictMonoOn (F a) (Ioo lo hi))
    (hCont : ∀ x ∈ Ioo lo hi, Continuous (fun a => F a x))
    (hLevel : ∀ a, F a (E a) = rank) :
    Continuous E := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε/2) (min ((E p-lo)/2) ((hi-E p)/2))
  have hp := hRange p
  have hδ : 0 < δ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.2 hp.1)) (half_pos (sub_pos.2 hp.2)))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδL : δ ≤ (E p-lo)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδH : δ ≤ (hi-E p)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : E p-δ ∈ Ioo lo hi :=
    ⟨by linarith only [hδL,hp.1],by linarith only [hδ,hp.2]⟩
  have hH : E p+δ ∈ Ioo lo hi :=
    ⟨by linarith only [hδ,hp.1],by linarith only [hδH,hp.2]⟩
  have hLF : F p (E p-δ) < rank := hLevel p ▸ (hStrict p hL hp (by linarith only [hδ]))
  have hHF : rank < F p (E p+δ) := hLevel p ▸ (hStrict p hp hH (by linarith only [hδ]))
  have hLeft : ∀ᶠ q in 𝓝 p, F q (E p-δ) < rank :=
    (hCont _ hL).continuousAt.eventually (Iio_mem_nhds hLF)
  have hRight : ∀ᶠ q in 𝓝 p, rank < F q (E p+δ) :=
    (hCont _ hH).continuousAt.eventually (Ioi_mem_nhds hHF)
  filter_upwards [hLeft,hRight] with q hqL hqH
  rw [← hLevel q] at hqL hqH
  have hLow := ((hStrict q).lt_iff_lt hL (hRange q)).1 hqL
  have hHigh := ((hStrict q).lt_iff_lt (hRange q) hH).1 hqH
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hLow,hδε,hε],by linarith only [hHigh,hδε,hε]⟩

end LevyProbe
