module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-! Normalize the finite Nevanlinna measure to a probability resolvent measure. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

private def imaginaryHeight (η : ℝ) : ℂ := Complex.I * (η : ℂ)

private theorem imaginaryHeight_im (η : ℝ) : (imaginaryHeight η).im = η := by
  simp [imaginaryHeight]

private def nevanlinnaWeight (η x : ℝ) : ℝ := η ^ 2 * (1 + x ^ 2) / (x ^ 2 + η ^ 2)

private theorem nevanlinnaWeight_nonneg (η x : ℝ) : 0 ≤ nevanlinnaWeight η x := by
  unfold nevanlinnaWeight
  positivity

private theorem nevanlinnaWeight_mono {η η' : ℝ} (hη : 0 < η) (hη' : η ≤ η') (x : ℝ) :
    nevanlinnaWeight η x ≤ nevanlinnaWeight η' x := by
  have hη'₀ := hη.trans_le hη'
  have hs : η ^ 2 ≤ η' ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hη') (add_nonneg hη.le hη'₀.le)]
  unfold nevanlinnaWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg (sq_nonneg x) (by positivity : 0 ≤ 1 + x ^ 2))]

private theorem tendsto_nevanlinnaWeight (x : ℝ) :
    Tendsto (fun η => nevanlinnaWeight η x) atTop (𝓝 (1 + x ^ 2)) := by
  have h0 : Tendsto (fun η : ℝ => x * η⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul x
  have h1 : Tendsto (fun η : ℝ => 1 + (x * η⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (h0.pow 2).const_add (1 : ℝ)
  have h := (tendsto_const_nhds.div h1 one_ne_zero (a := 1 + x ^ 2))
  change Tendsto (fun η : ℝ => (1 + x ^ 2) / (1 + (x * η⁻¹) ^ 2))
    atTop (𝓝 ((1 + x ^ 2) / 1)) at h
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  unfold nevanlinnaWeight
  have hη₂ : 0 < x ^ 2 + η ^ 2 := by positivity
  field_simp [hη.ne', hη₂.ne']
  ring

private theorem integrable_nevanlinnaWeight {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {η : ℝ} (hη : 0 < η) : Integrable (nevanlinnaWeight η) ρ := by
  have hz : imaginaryHeight η ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [imaginaryHeight] using hη
  have hI := (TauCeti.integrable_nevanlinnaKernel hz ρ).im.const_mul η
  apply hI.congr (ae_of_all _ fun x => ?_)
  change η * (TauCeti.nevanlinnaKernel (imaginaryHeight η) x).im = nevanlinnaWeight η x
  rw [TauCeti.nevanlinnaKernel_im, imaginaryHeight_im]
  unfold nevanlinnaWeight
  simp only [imaginaryHeight, Complex.normSq_apply, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im,
    Complex.ofReal_re, neg_zero, sub_zero, Complex.sub_im, Complex.I_mul_im,
    zero_sub, sq]
  ring

private theorem nevanlinna_normalized_im {F : ℂ → ℂ} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {b : ℝ}
    (hRep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (b : ℂ) * z + ∫ x, TauCeti.nevanlinnaKernel z x ∂ρ + (F Complex.I).re)
    {η : ℝ} (hη : 0 < η) :
    η * (F (imaginaryHeight η)).im = b * η ^ 2 + ∫ x, nevanlinnaWeight η x ∂ρ := by
  let z := imaginaryHeight η
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [z, imaginaryHeight] using hη
  have hK := TauCeti.integrable_nevanlinnaKernel hz ρ
  have hI : (∫ x, (TauCeti.nevanlinnaKernel z x).im ∂ρ) = (∫ x, TauCeti.nevanlinnaKernel z x ∂ρ).im :=
    integral_im hK
  change η * (F z).im = _
  rw [hRep z hz, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul,
    ← hI, imaginaryHeight_im, mul_add, ← integral_const_mul]
  congr 1
  · ring
  · apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [TauCeti.nevanlinnaKernel_im, imaginaryHeight_im]
    unfold nevanlinnaWeight
    simp only [z, imaginaryHeight, Complex.normSq_apply, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im,
      Complex.ofReal_re, neg_zero, sub_zero, Complex.sub_im, Complex.I_mul_im,
      zero_sub, sq]
    ring

/-- A normalized Pick function bounded by the inverse height is the resolvent transform of
a probability measure on the real line. -/
theorem exists_probabilityMeasure_eq_resolventIntegral {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hIm : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im)
    (hNorm : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ z.im⁻¹)
    (hTop : Tendsto (fun η : ℝ => η * (F (Complex.I * (η : ℂ))).im) atTop (𝓝 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ := by
  obtain ⟨ρ, b, hρ, hb, hRep⟩ := TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hF hIm
  let : IsFiniteMeasure ρ := hρ
  have hBnd (η : ℝ) (hη : 0 < η) : b * η ^ 2 ≤ 1 := by
    have h := nevanlinna_normalized_im hRep hη
    have hInt : 0 ≤ ∫ x, nevanlinnaWeight η x ∂ρ := integral_nonneg (nevanlinnaWeight_nonneg η)
    have hz : imaginaryHeight η ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [imaginaryHeight] using hη
    have hNorm' : η * (F (imaginaryHeight η)).im ≤ 1 := by
      have hN := (Complex.im_le_norm _).trans (hNorm _ hz)
      rw [imaginaryHeight_im] at hN
      convert mul_le_mul_of_nonneg_left hN hη.le using 1
      exact (mul_inv_cancel₀ hη.ne').symm
    linarith
  have hb₀ : b = 0 := by
    by_contra hne
    have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hne h.symm)
    have bh := hBnd (b⁻¹ + 1) (by positivity)
    have hbInv : b * (b⁻¹ + 1) = 1 + b := by rw [mul_add, mul_inv_cancel₀ hne, mul_one]
    have hηgt : 1 < b⁻¹ + 1 := by linarith [inv_pos.mpr hb']
    nlinarith [mul_le_mul_of_nonneg_left hηgt.le (show 0 ≤ b * (b⁻¹ + 1) by positivity)]
  subst b
  let weight (x : ℝ) : ℝ≥0 := Real.toNNReal (1 + x ^ 2)
  have hWeight (x : ℝ) : (weight x : ℝ) = 1 + x ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hWMeas : Measurable weight := by unfold weight; fun_prop
  let μ := ρ.withDensity (fun x => (weight x : ℝ≥0∞))
  let η (n : ℕ) : ℝ := (n : ℝ) + 1
  have hη (n : ℕ) : 0 < η n := by unfold η; positivity
  have hηTop : Tendsto η atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let k (n : ℕ) (x : ℝ) := ENNReal.ofReal (nevanlinnaWeight (η n) x)
  have hkMono : Monotone k := by
    intro n m hnm x
    apply ENNReal.ofReal_le_ofReal (nevanlinnaWeight_mono (hη n) ?_ x)
    dsimp [η]
    exact add_le_add_left (by exact_mod_cast hnm) 1
  have hkMeas (n : ℕ) : Measurable (k n) := by unfold k nevanlinnaWeight; fun_prop
  have hkSup (x : ℝ) : (⨆ n, k n x) = (weight x : ℝ≥0∞) := by
    have h₁ := tendsto_atTop_iSup (fun n m hnm => hkMono hnm x)
    have h₂ : Tendsto (fun n => k n x) atTop (𝓝 (ENNReal.ofReal (1 + x ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_nevanlinnaWeight x).comp hηTop)
    rw [← hWeight x, ENNReal.ofReal_coe_nnreal] at h₂
    exact tendsto_nhds_unique h₁ h₂
  have hLin (n : ℕ) : ∫⁻ x, k n x ∂ρ = ENNReal.ofReal (η n * (F (imaginaryHeight (η n))).im) := by
    rw [nevanlinna_normalized_im hRep (hη n), zero_mul, zero_add]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_nevanlinnaWeight (ρ := ρ) (hη n))
      (ae_of_all _ (nevanlinnaWeight_nonneg (η n)))).symm
  have hMass : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← funext hkSup,
      lintegral_iSup hkMeas hkMono]
    have h₁ : Tendsto (fun n => ∫⁻ x, k n x ∂ρ) atTop (𝓝 (⨆ n, ∫⁻ x, k n x ∂ρ)) :=
      tendsto_atTop_iSup (fun _ _ hnm => lintegral_mono (hkMono hnm))
    have h₂ : Tendsto (fun n => ∫⁻ x, k n x ∂ρ) atTop (𝓝 1) := by
      simp_rw [hLin]
      simpa only [ENNReal.ofReal_one, Function.comp_def, imaginaryHeight] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hTop.comp hηTop)
    exact tendsto_nhds_unique h₁ h₂
  let hμ : IsProbabilityMeasure μ := ⟨hMass⟩
  refine ⟨μ, hμ, ?_⟩
  let R (z : ℂ) (x : ℝ) := ((x : ℂ) - z)⁻¹
  have hRNorm (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (x : ℝ) :
      ‖R z x‖ ≤ z.im⁻¹ := by
    have hZ : 0 < z.im := hz
    unfold R
    rw [norm_inv]
    apply inv_anti₀ hZ
    have h := Complex.abs_im_le_norm ((x : ℂ) - z)
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hZ] using h
  have hRI (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : Integrable (R z) μ := by
    have hm : Measurable (R z) := by unfold R; fun_prop
    exact (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (hRNorm z hz))
  have hRBound (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      ‖∫ x, R z x ∂μ‖ ≤ z.im⁻¹ :=
    (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_ae (hRI z hz).norm (integrable_const (z.im⁻¹))
        (ae_of_all _ (hRNorm z hz)))
  let G (z : ℂ) (x : ℝ) := weight x • R z x
  have hG (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : Integrable (G z) ρ :=
    (integrable_withDensity_iff_integrable_smul hWMeas).mp (hRI z hz)
  have hKernel (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (x : ℝ) :
      TauCeti.nevanlinnaKernel z x = G z x - (x : ℂ) := by
    have hne : (x : ℂ) - z ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact (show 0 < z.im from hz).ne' him
    rw [TauCeti.nevanlinnaKernel_def]
    unfold G R
    simp only [NNReal.smul_def, hWeight, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow]
    field_simp [hne]
    ring
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  have hX : Integrable (fun x : ℝ => (x : ℂ)) ρ := by
    refine ((hG Complex.I hI).sub (TauCeti.integrable_nevanlinnaKernel hI ρ)).congr ?_
    filter_upwards with x
    change G Complex.I x - TauCeti.nevanlinnaKernel Complex.I x = (x : ℂ)
    rw [hKernel _ hI]
    ring
  let C : ℂ := (F Complex.I).re - ∫ x : ℝ, (x : ℂ) ∂ρ
  have hFormula (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      F z = (∫ x, R z x ∂μ) + C := by
    rw [hRep z hz, Complex.ofReal_zero, zero_mul, zero_add]
    simp_rw [hKernel z hz]
    rw [integral_sub (hG z hz) hX]
    have h := integral_withDensity_eq_integral_smul (μ := ρ) hWMeas (R z)
    change (∫ x, R z x ∂μ) = ∫ x, G z x ∂ρ at h
    rw [h]
    unfold C
    ring
  have hFzero : Tendsto (fun η => F (imaginaryHeight η)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have hz : imaginaryHeight η ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [imaginaryHeight] using hη
    simpa only [imaginaryHeight_im] using hNorm _ hz
  have hRzero : Tendsto (fun η => ∫ x, R (imaginaryHeight η) x ∂μ) atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have hz : imaginaryHeight η ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [imaginaryHeight] using hη
    simpa only [imaginaryHeight_im] using hRBound _ hz
  have hCzero : Tendsto (fun _ : ℝ => C) atTop (𝓝 (0 : ℂ)) := by
    rw [← sub_self (0 : ℂ)]
    refine (hFzero.sub hRzero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have hz : imaginaryHeight η ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa [imaginaryHeight] using hη
    rw [hFormula _ hz]
    ring
  have hC₀ : C = 0 := tendsto_nhds_unique tendsto_const_nhds hCzero
  intro z hz
  simpa only [hC₀, add_zero] using hFormula z hz

end LevyProbe
