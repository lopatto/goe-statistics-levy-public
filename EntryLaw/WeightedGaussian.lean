module

public import EntryLaw.RemovalLaplace
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.SubExponential

/-! Concentration of independent Gaussian absolute powers with deterministic weights. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace LevyProbe

private theorem abs_rpow_le_one_add_sq {α : ℝ} (hα : α ∈ Ioo 0 2) (x : ℝ) :
    |x|^α ≤ 1 + x^2 := by
  by_cases hx : |x| ≤ 1
  · have h := Real.rpow_le_rpow (abs_nonneg x) hx hα.1.le
    simpa only [Real.one_rpow] using h.trans (le_add_of_nonneg_right (sq_nonneg x))
  · have h := Real.rpow_le_rpow_of_exponent_le (not_le.mp hx).le hα.2.le
    rw [Real.rpow_two, sq_abs] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem integrable_exp_weighted_absPower_standardGaussian
    {α B c : ℝ} (hα : α ∈ Ioo 0 2) (hB : 0 < B) (hcB : c ≤ B) :
    Integrable (fun x : ℝ => Real.exp (c * |x|^α / (8*B))) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (c * |x|^α / (8*B)) ∂gaussianReal 0 1) ≤ 2 := by
  let f (x : ℝ) := Real.exp (c * |x|^α / (8*B))
  let g (x : ℝ) := Real.exp (1 / 8 : ℝ) * Real.exp ((1/8 : ℝ) * x^2)
  have hg0 : Integrable (fun x : ℝ => Real.exp ((1/8 : ℝ) * x^2)) (gaussianReal 0 1) := by
    simpa only [integrableExpSet, mem_ofPred_eq, one_mul] using
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1/8)).mpr (by norm_num)
  have hg : Integrable g (gaussianReal 0 1) := hg0.const_mul _
  have hle (x : ℝ) : f x ≤ g x := by
    dsimp only [f, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ B * (1 + x^2) / (8*B) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hcB (abs_rpow_le_one_add_sq hα x) (Real.rpow_nonneg (abs_nonneg _) _) hB.le)
          (by positivity)
      _ = _ := by field_simp [hB.ne']
  have hfM : Measurable f := by unfold f; fun_prop
  have hf : Integrable f (gaussianReal 0 1) :=
    hg.mono' hfM.aestronglyMeasurable
      (ae_of_all _ fun x => by
        have hp : 0 < f x := Real.exp_pos _
        simpa only [Real.norm_eq_abs, abs_of_pos hp] using hle x)
  refine ⟨hf, (integral_mono hf hg hle).trans ?_⟩
  have hmgf : (∫ x : ℝ, Real.exp ((1/8 : ℝ) * x^2) ∂gaussianReal 0 1) =
      (3 / 4 : ℝ) ^ (-1 / 2 : ℝ) := by
    have h := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := 1/8) (by norm_num)
    dsimp only [mgf] at h
    norm_num at h ⊢
    exact h
  have hOne : Real.exp (1/8 : ℝ) ≤ 8/7 := by
    have h := Real.add_one_le_exp (-(1/8 : ℝ))
    rw [Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/8 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h'
    linarith
  have hPower : (3 / 4 : ℝ) ^ (-1 / 2 : ℝ) ≤ 4/3 := by
    have hs : (3 / 4 : ℝ) ≤ Real.sqrt (3/4) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [← one_div, show (4/3 : ℝ) = 1/(3/4) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) hs
  dsimp only [g]
  rw [integral_const_mul, hmgf]
  exact (mul_le_mul hOne hPower (Real.rpow_nonneg (by norm_num) _) (by norm_num)).trans (by norm_num)

private theorem hasSubexponentialMGF_of_nonneg_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (hn : 0 ≤ᵐ[μ] f) {B : ℝ} (hB : 0 < B)
    (hint : Integrable (fun x => Real.exp (f x / B)) μ)
    (hbound : (∫ x, Real.exp (f x / B) ∂μ) ≤ 2) :
    TauCeti.Probability.HasSubexponentialMGF f (5 * B) μ := by
  have hfI : Integrable f μ := (hint.const_mul B).mono' hf.aestronglyMeasurable <| by
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    have h : f x / B ≤ Real.exp (f x / B) := by linarith [Real.add_one_le_exp (f x / B)]
    simpa only [mul_div_cancel₀ _ hB.ne'] using mul_le_mul_of_nonneg_left h hB.le
  have h θ (hθ : |θ| ≤ (5*B)⁻¹) :
      Integrable (fun x => Real.exp (θ * (f x - ∫ y, f y ∂μ))) μ ∧
        mgf (fun x => f x - ∫ y, f y ∂μ) μ θ ≤ Real.exp ((5*B)^2 * θ^2) := by
    have hsmall : B * |θ| ≤ 1/2 := by
      rw [← one_div] at hθ
      have h5 := (le_div_iff₀ (by positivity : 0 < 5*B)).mp hθ
      nlinarith
    obtain ⟨hi, hm⟩ := TauCeti.mgf_sub_integral_le_of_nonneg_exp_le_two hf hn hB hint hbound hsmall
    refine ⟨hi, hm.trans (Real.exp_le_exp.mpr ?_)⟩
    nlinarith [sq_nonneg (B*θ)]
  exact ⟨mul_pos (by norm_num) hB, hfI, fun θ hθ => (h θ hθ).1, fun θ hθ => (h θ hθ).2⟩

/-- Bernstein's estimate for independent standard Gaussians with bounded
real weights. The normalizing scale is independent of the dimension. -/
theorem measureReal_weighted_absPower_standardGaussian_tail_le {ι : Type*} [Fintype ι]
    {α B : ℝ} (hα : α ∈ Ioo 0 2) (hB : 0 < B)
    (w : ι → ℝ) (hw : ∀ j, |w j| ≤ B) {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {x | t ≤ |∑ j, w j * (|x j|^α - ∫ y : ℝ, |y|^α ∂gaussianReal 0 1)|} ≤
      2 * Real.exp (-t^2 / (4 * ((Fintype.card ι : ℝ) * (40*B)^2 + (40*B)*t))) := by
  let γ := gaussianReal 0 1
  let P := Measure.pi (fun _ : ι => γ)
  let f (j : ι) (x : ℝ) := w j * |x|^α
  let Y (j : ι) (x : ι → ℝ) := f j (x j)
  let Z (j : ι) (x : ι → ℝ) := Y j x - ∫ y, Y j y ∂P
  have hEval (j : ι) : MeasurePreserving (Function.eval j) P γ := measurePreserving_eval _ j
  have hfM (j : ι) : Measurable (f j) := by unfold f; fun_prop
  have hAux (j : ι) (c : ℝ) (hc : 0 ≤ c) (hcB : c ≤ B) :
      TauCeti.Probability.HasSubexponentialMGF (fun x : ι → ℝ => c * |x j|^α) (40*B) P := by
    let g (x : ℝ) := c * |x|^α
    have hg : Measurable g := by unfold g; fun_prop
    have hGM : AEMeasurable (fun x : ι → ℝ => g (x j)) P :=
      (hg.comp (measurable_pi_apply j)).aemeasurable
    have hM : Measurable (fun x : ℝ => Real.exp (g x / (8*B))) := by fun_prop
    obtain ⟨hInt, hMean⟩ := integrable_exp_weighted_absPower_standardGaussian hα hB hcB
    have hI : Integrable (fun x : ι → ℝ => Real.exp (g (x j) / (8*B))) P := by
      change Integrable ((fun x : ℝ => Real.exp (g x / (8*B))) ∘ Function.eval j) P
      rw [← integrable_map_measure hM.aestronglyMeasurable (hEval j).measurable.aemeasurable,
        (hEval j).map_eq]
      exact hInt
    have hE : (∫ x : ι → ℝ, Real.exp (g (x j) / (8*B)) ∂P) ≤ 2 := by
      rw [← integral_map (hEval j).measurable.aemeasurable hM.aestronglyMeasurable, (hEval j).map_eq]
      exact hMean
    convert hasSubexponentialMGF_of_nonneg_exp_bound P hGM
      (ae_of_all _ fun x => mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _))
      (by positivity : 0 < 8*B) hI hE using 1
    ring
  have hY (j : ι) : TauCeti.Probability.HasSubexponentialMGF (Y j) (40*B) P := by
    by_cases hj : 0 ≤ w j
    · exact hAux j _ hj ((le_abs_self _).trans (hw j))
    · have h := (hAux j (-w j) (neg_nonneg.mpr (le_of_not_ge hj))
         ((neg_le_abs _).trans (hw j))).neg
      convert h using 1
      funext x
      simp [Y, f]
  have hZI : iIndepFun Z P := by
    have hMeas (j : ι) : AEMeasurable (fun x : ℝ => f j x - ∫ y, Y j y ∂P) γ := by
      unfold f
      fun_prop
    exact iIndepFun_pi hMeas
  have hZMean (j : ι) : (∫ x, Z j x ∂P) = 0 := by
    dsimp only [Z]
    rw [integral_sub (hY j).integrable (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hZ (j : ι) (x : ι → ℝ) : Z j x = w j * (|x j|^α - ∫ y : ℝ, |y|^α ∂γ) := by
    have hi : Measurable (f j) := by unfold f; fun_prop
    have he : (∫ y, Y j y ∂P) = w j * ∫ y : ℝ, |y|^α ∂γ := by
      rw [← integral_map (hEval j).measurable.aemeasurable hi.aestronglyMeasurable, (hEval j).map_eq]
      exact integral_const_mul _ _
    dsimp only [Z]
    rw [he]
    dsimp only [Y, f]
    ring
  have h := hZI.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF (s := Finset.univ)
    (show 0 < 40*B by positivity) (fun j _ => (hY j).center) (fun j _ => hZMean j) ht
  simpa only [Finset.card_univ, hZ] using h


/-- The normalized weighted estimate at logarithmic scale, with any real weights. -/
theorem measureReal_weighted_standardGaussian_log_tail_le {ι : Type*} [Fintype ι]
    {α B : ℝ} (hα : α ∈ Ioo 0 2) (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (hLog : 2 ≤ Real.log N)
    (w : ι → ℝ) (hw : ∀ j, |w j| ≤ B) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {x | B * (Real.log N)^4 / Real.sqrt N <
        |(∑ j, w j * (|x j|^α - ∫ y : ℝ, |y|^α ∂gaussianReal 0 1)) / (N : ℝ)|} ≤
      2 * Real.exp (-(Real.log N)^2 / 6560) := by
  let L := Real.log N
  let s := Real.sqrt N
  let t := B*s*L^4
  let K := 40*B
  let D := 4 * ((Fintype.card ι : ℝ) * K^2 + K*t)
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let Q (x : ι → ℝ) := ∑ j, w j * (|x j|^α - ∫ y : ℝ, |y|^α ∂gaussianReal 0 1)
  change P.real {x | B*L^4/s < |Q x / (N : ℝ)|} ≤ 2 * Real.exp (-L^2/6560)
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := Real.sqrt_pos.mpr hNreal
  have hs₂ : s^2 = (N : ℝ) := Real.sq_sqrt hNreal.le
  have hL : 0 < L := by linarith
  have ht : 0 < t := mul_pos (mul_pos hB hs) (pow_pos hL _)
  have hK : 0 < K := mul_pos (by norm_num) hB
  have hD : 0 < D := by positivity
  have hS : {x | B*L^4/s < |Q x / (N : ℝ)|} ⊆ {x | t ≤ |Q x|} := by
    intro x hx
    have h : B*L^4/s < |Q x| / (N : ℝ) := by
      simpa only [abs_div, abs_of_pos hNreal] using (show B*L^4/s < |Q x / (N : ℝ)| from hx)
    have hEq : (B*L^4/s) * (N : ℝ) = t := by
      calc
        _ = (B*L^4/s) * s^2 := by rw [hs₂]
        _ = _ := by dsimp only [t]; field_simp [hs.ne']
    exact hEq.symm.trans_le ((lt_div_iff₀ hNreal).mp h).le
  have hBase := measureReal_weighted_absPower_standardGaussian_tail_le hα hB w hw ht
  refine (measureReal_mono hS).trans (hBase.trans ?_)
  have hsN : s ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr (Nat.one_le_cast.mpr hN))
  have hDim' : (Fintype.card ι : ℝ) ≤ N := Nat.cast_le.mpr hDim
  have hL₁ : 1 ≤ L := by linarith
  have hPow₂ : L^2 ≤ L^8 := pow_le_pow_right₀ hL₁ (by decide)
  have hPow₆ : L^6 ≤ L^8 := pow_le_pow_right₀ hL₁ (by decide)
  have hTerm₁ : L^2 * (Fintype.card ι : ℝ) ≤ (N : ℝ) * L^8 := by
    rw [mul_comm (L^2)]
    exact mul_le_mul hDim' hPow₂ (sq_nonneg _) hNreal.le
  have hTerm₂ : s * L^6 ≤ (N : ℝ) * L^8 :=
    mul_le_mul hsN hPow₆ (pow_nonneg hL.le _) hNreal.le
  have hExp : L^2 * D ≤ 6560 * t^2 := by
    calc
      _ = 6400 * B^2 * (L^2 * (Fintype.card ι : ℝ)) + 160 * B^2 * (s * L^6) := by
        dsimp only [D, K, t]
        ring
      _ ≤ 6400 * B^2 * ((N : ℝ)*L^8) + 160 * B^2 * ((N : ℝ)*L^8) :=
        add_le_add (mul_le_mul_of_nonneg_left hTerm₁ (by positivity))
          (mul_le_mul_of_nonneg_left hTerm₂ (by positivity))
      _ = _ := by
        dsimp only [t]
        calc
          _ = 6560 * (B^2 * (N : ℝ) * L^8) := by ring
          _ = _ := by rw [← hs₂]; ring
  change 2 * Real.exp (-t^2/D) ≤ 2 * Real.exp (-L^2/6560)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  simp only [neg_div, neg_le_neg_iff]
  exact (div_le_div_iff₀ (by norm_num) hD).mpr (by
    simpa only [mul_comm (6560 : ℝ)] using hExp)


/-- `randomvariablenearexpectation2`: the weighted Gaussian sum for a fixed
minor diagonal, at the stated power of the height and logarithmic scale. -/
theorem measureReal_weighted_absPower_standardGaussian_log_tail_le {ι : Type*} [Fintype ι]
    {α η : ℝ} (hα : α ∈ Ioo 0 2) (hη : 0 < η)
    {N : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (hLog : 2 ≤ Real.log N)
    (d : ι → ℝ) (hd₀ : ∀ j, 0 ≤ d j) (hd : ∀ j, d j ≤ η⁻¹) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {x | (Real.log N)^4 / (Real.sqrt N * η^(α/2)) <
        |(∑ j, (d j)^(α/2) * (|x j|^α - ∫ y : ℝ, |y|^α ∂gaussianReal 0 1)) / (N : ℝ)|} ≤
      2 * Real.exp (-(Real.log N)^2 / 6560) := by
  let p := α/2
  let B := (η^p)⁻¹
  have hB : 0 < B := inv_pos.mpr (Real.rpow_pos_of_pos hη _)
  have hW j : |(d j)^p| ≤ B := by
    have hExp : 0 ≤ p := div_nonneg hα.1.le (by norm_num)
    rw [abs_of_nonneg (Real.rpow_nonneg (hd₀ j) _)]
    refine (Real.rpow_le_rpow (hd₀ j) (hd j) hExp).trans_eq ?_
    dsimp only [B]
    rw [← one_div η, Real.div_rpow zero_le_one hη.le, Real.one_rpow, one_div]
  have h := measureReal_weighted_standardGaussian_log_tail_le hα hB hN hDim hLog (fun j => (d j)^p) hW
  have heq : B * (Real.log N)^4 / Real.sqrt N = (Real.log N)^4 / (Real.sqrt N * η^(α/2)) := by
    dsimp only [B, p]
    ring
  rwa [heq] at h

/-- The complex weighted estimate used when replacing the stable row's Gaussian
weights by their mean. The two real component bounds use the same coefficient bound. -/
theorem measureReal_complexWeighted_standardGaussian_log_tail_le {ι : Type*} [Fintype ι]
    {α B : ℝ} (hα : α ∈ Ioo 0 2) (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (hLog : 2 ≤ Real.log N)
    (w : ι → ℂ) (hw : ∀ j, ‖w j‖ ≤ B) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real
      {x | 2 * (B * (Real.log N)^4 / Real.sqrt N) <
        ‖(∑ j, w j * ((|x j|^α - ∫ y : ℝ, |y|^α ∂gaussianReal 0 1) : ℝ)) / (N : ℝ)‖} ≤
      4 * Real.exp (-(Real.log N)^2 / 6560) := by
  let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let u := B * (Real.log N)^4 / Real.sqrt N
  let Q (x : ι → ℝ) := (∑ j, w j * ((|x j|^α - m : ℝ) : ℂ)) / (N : ℝ)
  let R (x : ι → ℝ) := (∑ j, (w j).re * (|x j|^α - m)) / (N : ℝ)
  let I (x : ι → ℝ) := (∑ j, (w j).im * (|x j|^α - m)) / (N : ℝ)
  have hR (x : ι → ℝ) : (Q x).re = R x := by
    simp [Q, R, Complex.div_natCast_re, Complex.mul_re, Complex.re_sum]
  have hI (x : ι → ℝ) : (Q x).im = I x := by
    simp [Q, I, Complex.div_natCast_im, Complex.mul_im, Complex.im_sum]
  have hsubset : {x | 2*u < ‖Q x‖} ⊆ {x | u < |R x|} ∪ {x | u < |I x|} := by
    intro x hx
    change u < |R x| ∨ u < |I x|
    by_contra hn
    push Not at hn
    have h := Complex.norm_le_abs_re_add_abs_im (Q x)
    rw [hR, hI] at h
    have hx' : 2*u < ‖Q x‖ := hx
    linarith [hn.1, hn.2]
  have hRt := measureReal_weighted_standardGaussian_log_tail_le hα hB hN hDim hLog
    (fun j => (w j).re) (fun j => (Complex.abs_re_le_norm _).trans (hw j))
  have hIt := measureReal_weighted_standardGaussian_log_tail_le hα hB hN hDim hLog
    (fun j => (w j).im) (fun j => (Complex.abs_im_le_norm _).trans (hw j))
  change P.real {x | 2*u < ‖Q x‖} ≤ _
  calc
    _ ≤ P.real ({x | u < |R x|} ∪ {x | u < |I x|}) := measureReal_mono hsubset
    _ ≤ P.real {x | u < |R x|} + P.real {x | u < |I x|} := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hRt hIt).trans_eq (by ring)


/-- The absolute-power mean used in the comparisons is finite and positive. -/
theorem standardGaussian_absPower_integrable_and_pos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Integrable (fun x : ℝ => |x|^α) (gaussianReal 0 1) ∧
      0 < ∫ x : ℝ, |x|^α ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  have hE : Integrable (fun x : ℝ => Real.exp (|x|^α / 8)) γ := by
    simpa only [one_mul, mul_one] using
      (integrable_exp_weighted_absPower_standardGaussian (c := 1) hα zero_lt_one le_rfl).1
  have hMeas : Measurable (fun x : ℝ => |x|^α) := by fun_prop
  have hInt : Integrable (fun x : ℝ => |x|^α) γ := by
    refine (hE.const_mul 8).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    linarith [Real.add_one_le_exp (|x|^α/8)]
  refine ⟨hInt, (integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) _) hInt).mpr ?_⟩
  have hs : Function.support (fun x : ℝ => |x|^α) = ({0} : Set ℝ)ᶜ := by
    ext x
    change |x|^α ≠ 0 ↔ x ≠ 0
    exact not_congr ((Real.rpow_eq_zero (abs_nonneg x) hα.1.ne').trans abs_eq_zero)
  have h₀ : γ {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  rw [hs, measure_compl (measurableSet_singleton _) (by finiteness), h₀, tsub_zero, measure_univ]
  exact zero_lt_one

end LevyProbe
