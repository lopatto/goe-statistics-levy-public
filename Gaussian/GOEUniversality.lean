module

public import Gaussian.GOEDensity
public import Gaussian.GOEUnfolding
import EntryLaw.GaussianTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The random removed start satisfies the deterministic Gaussian-flow hypotheses on a good event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

private theorem flow_window {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) (p : Cutoffs α) (law : EntryLaw α)
    {δ q : ℝ} (hδ : 0 < δ) (hrate : 6 * δ < (2 - α) * p.ν)
    (hleft : (2 - α) * p.ν + δ < q) (hright : q + δ < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      let r := (n : ℝ) ^ (-2 * δ)
      let low := (n : ℝ) ^ (-q)
      let s := gaussianTime p law n
      0 < r ∧ r < (n : ℝ) ^ (-δ) ∧
        (n : ℝ) ^ (δ - 1) < low ∧ low < (n : ℝ) ^ (-2 * δ) * r ^ 2 ∧
        (n : ℝ) ^ δ * low < s ∧ s < (n : ℝ) ^ (-δ) * r ^ 2 := by
  have ht := eventually_gaussianTime_between_powers hα p law
    (lo := δ - q) (hi := -5 * δ) (by nlinarith) (by nlinarith)
  filter_upwards [eventually_gt_atTop (1 : ℕ), ht] with n hn htn
  dsimp only
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn₁
  have hsq : ((n : ℝ) ^ (-2 * δ)) ^ (2 : ℕ) = (n : ℝ) ^ (-4 * δ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 * δ)) 2, ← Real.rpow_mul hn₀.le]
    congr 1
    norm_num
    ring
  have hbound : (n : ℝ) ^ (-2 * δ) * ((n : ℝ) ^ (-2 * δ)) ^ (2 : ℕ) = (n : ℝ) ^ (-6 * δ) := by
    rw [hsq, ← Real.rpow_add hn₀]
    congr 1
    ring
  have htime : (n : ℝ) ^ (-δ) * ((n : ℝ) ^ (-2 * δ)) ^ (2 : ℕ) = (n : ℝ) ^ (-5 * δ) := by
    rw [hsq, ← Real.rpow_add hn₀]
    congr 1
    ring
  refine ⟨zero_lt_one.trans hn, Real.rpow_pos_of_pos hn₀ _,
    Real.rpow_lt_rpow_of_exponent_lt hn₁ (by linarith),
    Real.rpow_lt_rpow_of_exponent_lt hn₁ (by linarith), ?_, ?_, ?_⟩
  · rw [hbound]
    exact Real.rpow_lt_rpow_of_exponent_lt hn₁ (by linarith)
  · rw [← Real.rpow_add hn₀, show δ + -q = δ - q from rfl]
    exact htn.1
  · rw [htime]
    exact htn.2

private theorem norm_shiftedSpectralPoint_le (E u η : ℝ) (hη : 0 ≤ η) :
    ‖(u : ℂ) + Complex.I * (η : ℂ) - (E : ℂ)‖ ≤ |u - E| + η := by
  rw [show (u : ℂ) + Complex.I * (η : ℂ) - (E : ℂ) = ((u - E : ℝ) : ℂ) + Complex.I * (η : ℂ) by
    push_cast
    ring]
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, abs_of_nonneg hη]
    using norm_add_le (((u - E : ℝ) : ℂ)) (Complex.I * (η : ℂ))

/-- `universalityperturbation3`: the noisy removal is universal at the limiting Lévy density,
given the deterministic Gaussian-flow comparison and the GOE compact factorial bound. -/
theorem fixedEnergyUniversal_perturbed_of_removalLocalLaw
    (flow : GeneralGaussianFlow) (boundary : SubordinationBoundary) (goeCompact : GOECompactBound)
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) (p : Cutoffs α) (law : EntryLaw α)
    {lo hi q high rate : ℝ} {power : ℝ → ℝ} (hhigh : 0 < high) (hrate : 0 < rate)
    (hq : (2 - α) * p.ν < q) (hq₁ : q < 1)
    (hboundary : BoundaryRegular α (Icc lo hi)) (hlocal : RemovalLocalLaw p law (Icc lo hi) q high rate power)
    {E : ℝ} (hE : E ∈ Ioo lo hi) :
    FixedEnergyUniversal (perturbedLaw p law) (fun _ => density α) E := by
  let ρ := density α E
  obtain ⟨hρ, hlimit⟩ := hboundary E (Ioo_subset_Icc_self hE)
  refine ⟨fun _ _ => hρ, ?_⟩
  intro k hk F hF hsupp
  let a := (2 - α) * p.ν
  have ha : 0 < a := mul_pos (sub_pos.mpr hα₂) (p.ρ_pos.trans p.ρ_lt_ν)
  obtain ⟨δ, hδ, hδsmall⟩ := exists_between (show 0 < min a (min (q-a) (1-q)) / 6 by
    exact div_pos (lt_min ha (lt_min (sub_pos.mpr hq) (sub_pos.mpr hq₁))) (by norm_num))
  have hδa : 6 * δ < a := by linarith [min_le_left a (min (q-a) (1-q))]
  have hδqa : a + δ < q := by
    have h := (min_le_right a (min (q-a) (1-q))).trans (min_le_left _ _)
    linarith
  have hδq : q + δ < 1 := by
    have h := (min_le_right a (min (q-a) (1-q))).trans (min_le_right _ _)
    linarith
  have hδ₁ : δ < 1 := by linarith [ha.trans hq]
  let low (n : ℕ) := Real.rpow n (-q)
  let r (n : ℕ) := Real.rpow n (-2 * δ)
  let s := gaussianTime p law
  let D : ℝ := k + 1
  obtain ⟨A, hA, C, hC, C', hC', htail⟩ :=
    exists_traceGoodStarts_of_removalLocalLaw hα hlocal D (by dsimp [D]; positivity)
  let err (n : ℕ) := C * Real.rpow n (-rate)
  let G (n : ℕ) := traceGoodStarts (n := n) α (Icc lo hi) (low n) high (err n) A
  have hG (n : ℕ) : MeasurableSet (G n) := (isClosed_traceGoodStarts _ _ _ _ _ _).measurableSet
  have hscope := flow_window ⟨hα, hα₂⟩ p law hδ hδa hδqa hδq
  have hpow (e : ℝ) (he : 0 < e) : Tendsto (fun n : ℕ => Real.rpow n (-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hrlim : Tendsto r atTop (𝓝 0) := by simpa [r] using hpow (2 * δ) (by positivity)
  have hlowlim : Tendsto low atTop (𝓝 0) := hpow q (ha.trans hq)
  have herrlim : Tendsto err atTop (𝓝 0) := by simpa [err] using (hpow rate hrate).const_mul C
  obtain ⟨d, hd, hmod⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimit (ρ / 2) (half_pos hρ)
  let high' := min high (d / 3)
  have hhigh' : 0 < high' := lt_min hhigh (by positivity)
  have hcap : high' ≤ high := min_le_left _ _
  let L := Real.pi * ρ / 2
  have hL : 0 < L := by dsimp [L]; positivity
  let B := max A (max (2 / L) (3 * L + 1))
  have hAB : A ≤ B := le_max_left _ _
  have hB := hA.trans_le hAB
  have hB₁ : 1 / B ≤ L / 2 := by
    have hL' : 2 / L ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    apply (div_le_iff₀ (zero_lt_one.trans hB)).2
    have h := (div_le_iff₀ hL).1 hL'
    nlinarith
  have hB₂ : 3 * L + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hinterval : ∀ᶠ n in atTop, Icc (E - r n) (E + r n) ⊆ Icc lo hi := by
    have hin : 0 < min (E - lo) (hi - E) := lt_min (sub_pos.mpr hE.1) (sub_pos.mpr hE.2)
    filter_upwards [hrlim.eventually (eventually_lt_nhds hin)] with n hn u hu
    exact ⟨by linarith [hu.1, hn.trans_le (min_le_left _ _)],
      by linarith [hu.2, hn.trans_le (min_le_right _ _)]⟩
  have hreg : ∀ᶠ n in atTop, ∀ x ∈ G n, RegularAt x E (r n) (low n) high' B := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hinterval,
      hrlim.eventually (eventually_lt_nhds (show 0 < d/3 by positivity)),
      herrlim.eventually (eventually_lt_nhds (lt_min (half_pos hL) one_pos))] with n hn hwin hrsmall herr x hx
    apply regularAt_of_mem_traceGoodStarts hx (by exact_mod_cast hn) hAB hB hwin le_rfl hcap
    intro u η hrect
    have hη := hrect.2.1
    have hηhigh := hrect.2.2.2.trans (min_le_right _ _)
    have hu : |u - E| ≤ r n := abs_le.mpr ⟨by linarith [hrect.1.1], by linarith [hrect.1.2]⟩
    have hz : dist ((u : ℂ) + Complex.I * (η : ℂ)) (E : ℂ) < d := by
      rw [dist_eq_norm]
      exact (norm_shiftedSpectralPoint_le E u η hη.le).trans_lt (by linarith)
    have hzim : 0 < ((u : ℂ) + Complex.I * (η : ℂ)).im := by simpa [Complex.add_im, Complex.mul_im] using hη
    have hm := hmod hzim hz
    rw [Real.dist_eq] at hm
    change |(stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im / Real.pi - ρ| < ρ / 2 at hm
    have hm' := abs_lt.mp hm
    have hml : ρ / 2 < (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im / Real.pi := by
      linarith [hm'.1]
    have hmu : (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im / Real.pi < 3 * ρ / 2 := by
      linarith [hm'.2]
    have hl := (lt_div_iff₀ Real.pi_pos).mp hml
    have hu' := (div_lt_iff₀ Real.pi_pos).mp hmu
    have herr₁ := herr.trans_le (min_le_left _ _)
    have herr₂ := herr.trans_le (min_le_right _ _)
    dsimp [L] at hB₁ hB₂ herr₁
    constructor <;> nlinarith
  have hheight : ∀ᶠ n in atTop, low n ≤ high' :=
    (hlowlim.eventually (eventually_lt_nhds hhigh')).mono fun _ hn => hn.le
  have hpowB : ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop _
  have hgeometry : ∀ᶠ n in atTop, 0 < n ∧ 0 < s n ∧ 0 < low n ∧ Real.sqrt (s n) ≤ r n ∧
      2 * Real.sqrt (s n) ≤ high' ∧ low n * B ≤ s n := by
    filter_upwards [hscope, hpowB, hrlim.eventually (eventually_lt_nhds (half_pos hhigh'))]
      with n hsn hBpow hrheight
    rcases hsn with ⟨hn, hr, _, _, _, hstime, hsupper⟩
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : 0 < low n := Real.rpow_pos_of_pos hn₀ _
    have hs : 0 < s n := (mul_pos (Real.rpow_pos_of_pos hn₀ δ) hlow).trans hstime
    have hsqrt : Real.sqrt (s n) ≤ r n := (Real.sqrt_le_iff).mpr ⟨hr.le,
      hsupper.le.trans (mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)))⟩
    have hscaled : low n * B ≤ (n : ℝ) ^ δ * low n := by
      rw [mul_comm (low n) B]
      exact mul_le_mul_of_nonneg_right hBpow hlow.le
    exact ⟨hn, hs, hlow, hsqrt, by linarith, hscaled.trans hstime.le⟩
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, |freeDensity x (s n) E - ρ| < ε := by
    intro ε hε
    obtain ⟨d', hd', hprofile⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimit (ε / 2) (half_pos hε)
    have herr' : Tendsto (fun n => err n / Real.pi) atTop (𝓝 0) := by
      simpa only [zero_div] using herrlim.div_const Real.pi
    filter_upwards [hgeometry, hheight, hinterval, hreg,
      hrlim.eventually (eventually_lt_nhds (half_pos hd')),
      herr'.eventually (eventually_lt_nhds (half_pos hε))]
      with n hgeom hη hwin hregn hrsmall herr x hx
    rcases hgeom with ⟨hn, hs, hlow, hsqrt, hcapn, hscaled⟩
    have hdens := abs_freeDensity_sub_le_of_traceGoodStart hn boundary hx (hregn x hx)
      hs hlow hη hwin hcap hsqrt hcapn hscaled (error := ε / 2) (by
        intro z hz hzE
        have hdist : dist z (E : ℂ) < d' := by rw [dist_eq_norm]; linarith
        simpa only [Real.dist_eq] using (hprofile hz hdist).le)
    linarith
  have hbad : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (removedLaw p law n).real (G n)ᶜ) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (g := fun n : ℕ => C' * Real.rpow n (-1)) _
      (by simpa only [mul_zero] using (hpow 1 one_pos).const_mul C')
    filter_upwards [htail, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (n : ℝ)^k)).trans_eq ?_
    change (n : ℝ)^k * (C' * (n : ℝ)^(-D)) = C' * (n : ℝ)^(-(1 : ℝ))
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hn₀]
    congr 2
    dsimp [D]
    ring
  have hwindow : ∀ᶠ n in atTop, 0 < r n ∧ r n < Real.rpow n (-δ) ∧
      Real.rpow n (δ - 1) < low n ∧ low n < Real.rpow n (-2 * δ) * (r n) ^ 2 ∧
      Real.rpow n δ * low n < s n ∧ s n < Real.rpow n (-δ) * (r n) ^ 2 ∧
      ∀ x ∈ G n, RegularAt x E (r n) (low n) high' B := by
    filter_upwards [hscope, hreg] with n hn hregn
    rcases hn with ⟨_, hr, hr', hl, hl', hs, hs'⟩
    exact ⟨hr, hr', hl, hl', hs, hs', hregn⟩
  have ht := tendsto_factorialTest_gaussianMixture_of_good flow goeCompact (removedLaw p law) G hG
    E ρ δ high' B low r s hρ hδ hδ₁ hhigh' hB hwindow hclose k hk F hF hsupp hbad
  simpa only [s, ← perturbedLaw_eq_gaussianMixture, factorialTest, sub_zero] using ht

end LevyProbe
