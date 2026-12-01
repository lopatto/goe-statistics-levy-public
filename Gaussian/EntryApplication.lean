module

public import Gaussian.GOEStart
public import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import EntryLaw.GaussianTime
import Comparison.ResolventHeight

/-! Conditioning quantitative entry estimates on the removed matrix. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LevyProbe

/-- `estimatetij1201`: average a uniform conditional Gaussian failure bound and
add the probability that the initial matrix is outside its good event. -/
theorem gaussianMixture_real_le_of_good {n : ℕ} (μ : Measure (UpperEntries n))
    [IsProbabilityMeasure μ] (s : ℝ) {good bad : Set (UpperEntries n)}
    (hg : MeasurableSet good) (hb : MeasurableSet bad) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x ∈ good, (gaussianFrom x s).real bad ≤ p) :
    (gaussianMixture μ s).real bad ≤ p + μ.real goodᶜ := by
  have hadd : Measurable (addGaussian (n := n) s) := by
    unfold addGaussian
    fun_prop
  let B : Set (UpperEntries n × UpperEntries n) := addGaussian s ⁻¹' bad
  have hB : MeasurableSet B := hadd hb
  let f (x : UpperEntries n) := (goe n) (Prod.mk x ⁻¹' B)
  have hf (x : UpperEntries n) : f x = gaussianFrom x s bad := by
    change f x = (goe n).map (addGaussian s ∘ Prod.mk x) bad
    rw [Measure.map_apply (hadd.comp measurable_prodMk_left) hb]; rfl
  have h1 : (∫⁻ x in good, f x ∂μ) ≤ ENNReal.ofReal p := by
    calc
      _ ≤ ∫⁻ _ in good, ENNReal.ofReal p ∂μ := setLIntegral_mono' hg (fun x hx => by
        rw [hf, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (h x hx))
      _ = ENNReal.ofReal p * μ good := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := mul_le_of_le_one_right' (prob_le_one : μ good ≤ 1)
  have h2 : (∫⁻ x in goodᶜ, f x ∂μ) ≤ μ goodᶜ := by
    calc
      _ ≤ ∫⁻ _ in goodᶜ, 1 ∂μ := lintegral_mono (fun x => prob_le_one)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have htot : gaussianMixture μ s bad ≤ ENNReal.ofReal p + μ goodᶜ := by
    rw [gaussianMixture, Measure.map_apply hadd hb, Measure.prod_apply hB]
    change (∫⁻ x, f x ∂μ) ≤ _
    rw [← lintegral_add_compl f hg]
    exact add_le_add h1 h2
  calc
    _ ≤ (ENNReal.ofReal p + μ goodᶜ).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩) htot
    _ = _ := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.toReal_ofReal hp]
      rfl

/-- `estimatetij1201`: strict resolvent failure over any deterministic set of
positive-height witnesses is open in the entries of the perturbed matrix. -/
theorem isOpen_entryFailure {n : ℕ} (K : Set ℝ) (low B : ℝ) :
    IsOpen {y : UpperEntries n | ∃ E η i j, E ∈ K ∧ 0 < η ∧ low ≤ η ∧
      B < ‖resolventEntry y i j E η‖} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨E, η, i, j, hE, hη, hl, hy⟩
  have hc : Continuous (fun x : UpperEntries n => ‖resolventEntry x i j E η‖) :=
    (continuous_resolventEntry i j E η hη.ne').norm
  refine mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds hy) ?_
  exact fun x hx => ⟨E, η, i, j, hE, hη, hl, hx⟩

/-- `estimatetij1201`: cover an inner compact interval with finitely many
smaller windows whose doubled windows lie inside the original interval. -/
theorem exists_finite_entryWindows {lo hi lo' hi' r : ℝ}
    (hr : 0 < r) (hleft : r ≤ lo'-lo)
    (hright : r ≤ hi-hi') :
    ∃ centers : Finset (Icc lo' hi'), Icc lo' hi' ⊆
      ⋃ E ∈ centers, Icc ((E : ℝ)-r/2) ((E : ℝ)+r/2) ∧
      ∀ E ∈ centers, Icc ((E : ℝ)-r) ((E : ℝ)+r) ⊆ Icc lo hi := by
  classical
  let U (E : Icc lo' hi') := Ioo ((E : ℝ)-r/2) ((E : ℝ)+r/2)
  have hc : Icc lo' hi' ⊆ ⋃ E, U E := fun E hE =>
    mem_iUnion.2 ⟨⟨E, hE⟩, by change E-r/2 < E ∧ E < E+r/2; constructor <;> linarith⟩
  obtain ⟨centers, hcenters⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hc
  refine ⟨centers, hcenters.trans ?_, ?_⟩
  · exact iUnion₂_mono fun _ _ => Ioo_subset_Icc_self
  · intro E _ t ht
    exact ⟨by linarith [E.2.1, ht.1], by linarith [E.2.2, ht.2]⟩


/-- `estimatetij1201`: positive continuous boundary limits give uniform
two-sided trace bounds up to a fixed positive height on a compact interval. -/
theorem exists_stieltjes_im_bounds_of_boundaryRegular {α lo hi : ℝ}
    (hli : lo ≤ hi) (h : BoundaryRegular α (Icc lo hi)) :
    ∃ L > 0, ∃ U > 0, ∃ H > (0 : ℝ), ∀ u ∈ Icc lo hi, ∀ η ∈ Ioc 0 H,
      L ≤ (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im ∧
      (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im ≤ U := by
  classical
  let K := Icc lo hi
  have hball (E : K) : ∃ r > 0, ∀ z : ℂ, 0 < z.im → dist z (E.1 : ℂ) < r →
      density α E.1 * Real.pi / 2 ≤ (stieltjes α z).im ∧
      (stieltjes α z).im ≤ 2 * density α E.1 * Real.pi := by
    obtain ⟨hρ, ht⟩ := h E.1 E.2
    obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht _ (half_pos hρ)
    refine ⟨r, hr, fun z hz hz' => ?_⟩
    have hb := hball hz hz'
    rw [Real.dist_eq, abs_sub_lt_iff] at hb
    have hl : density α E.1 / 2 ≤ (stieltjes α z).im / Real.pi := by linarith only [hb.2]
    have hu : (stieltjes α z).im / Real.pi ≤ 2 * density α E.1 := by linarith only [hb.1, hρ]
    exact ⟨by linarith only [(le_div_iff₀ Real.pi_pos).1 hl],
      (div_le_iff₀ Real.pi_pos).1 hu⟩
  choose rad hrad hlocal using hball
  let V (E : K) := Ioo (E.1-rad E/2) (E.1+rad E/2)
  have hcover : K ⊆ ⋃ E, V E := by
    intro u hu
    refine mem_iUnion.2 ⟨⟨u, hu⟩, ?_⟩
    change u-rad ⟨u, hu⟩/2 < u ∧ u < u+rad ⟨u, hu⟩/2
    constructor <;> linarith only [hrad ⟨u, hu⟩]
  obtain ⟨centers, hcenters⟩ := isCompact_Icc.elim_finite_subcover V (fun _ => isOpen_Ioo) hcover
  have hcenters₀ : centers.Nonempty := by
    have hm := hcenters (show lo ∈ K from ⟨le_rfl, hli⟩)
    obtain ⟨E, hE, _⟩ := mem_iUnion₂.mp hm
    exact ⟨E, hE⟩
  let L₀ (E : K) := density α E.1 * Real.pi / 2
  let U₀ (E : K) := 2 * density α E.1 * Real.pi
  let H₀ (E : K) := rad E / 2
  have hL₀ (E : K) : 0 < L₀ E := div_pos (mul_pos (h _ E.2).1 Real.pi_pos) (by norm_num)
  have hU₀ (E : K) : 0 < U₀ E :=
    mul_pos (mul_pos (by norm_num) (h _ E.2).1) Real.pi_pos
  refine ⟨centers.inf' hcenters₀ L₀, (Finset.lt_inf'_iff _).2 (fun E _ => hL₀ E),
    centers.sup' hcenters₀ U₀, ?_, centers.inf' hcenters₀ H₀,
    (Finset.lt_inf'_iff _).2 (fun E _ => half_pos (hrad E)), ?_⟩
  · obtain ⟨E, hE⟩ := hcenters₀
    exact (hU₀ E).trans_le (Finset.le_sup' U₀ hE)
  · intro u hu η hη
    obtain ⟨E, hE, hEt⟩ := mem_iUnion₂.mp (hcenters hu)
    have hηmax : η ≤ rad E / 2 := hη.2.trans (Finset.inf'_le H₀ hE)
    have huE : |u-E.1| < rad E/2 := by
      apply abs_lt.mpr
      exact ⟨by linarith only [hEt.1], by linarith only [hEt.2]⟩
    let z := (u : ℂ) + Complex.I * (η : ℂ)
    have hz : 0 < z.im := by simpa [z, Complex.add_im, Complex.mul_im] using hη.1
    have hz' : dist z (E.1 : ℂ) < rad E := by
      rw [dist_eq_norm, show z - (E.1 : ℂ) = ((u - E.1 : ℝ) : ℂ) + Complex.I * (η : ℂ)
        by simp [z]; ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη.1]
      linarith only [huE, hηmax]
    obtain ⟨hl, hh⟩ := hlocal E z hz hz'
    exact ⟨(Finset.inf'_le L₀ hE).trans hl, hh.trans (Finset.le_sup' U₀ hE)⟩


private def diagonalGoodStarts {n : ℕ} (K : Set ℝ) (low high B : ℝ) :
    Set (UpperEntries n) :=
  {x | ∀ u η i, InRectangle K low high u η → ‖diagonalResolvent x i u η‖ ≤ B}

private theorem isClosed_diagonalGoodStarts {n : ℕ} (K : Set ℝ) (low high B : ℝ) :
    IsClosed (diagonalGoodStarts (n := n) K low high B) := by
  let slices := {z : ℝ × ℝ // InRectangle K low high z.1 z.2}
  have hsets : diagonalGoodStarts (n := n) K low high B =
      ⋂ (z : slices), ⋂ (i : Fin n),
        {x | ‖diagonalResolvent x i z.1.1 z.1.2‖ ≤ B} := by
    ext x
    simp only [diagonalGoodStarts, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hx z i => hx _ _ i z.2
    · exact fun hx u η i hrect => hx ⟨(u,η), hrect⟩ i
  rw [hsets]
  refine isClosed_iInter fun z => isClosed_iInter fun i => ?_
  exact isClosed_le (continuous_resolventEntry i i _ _ z.2.2.1.ne').norm continuous_const

private theorem eventually_diagonalGoodStarts {α : ℝ} {p : Cutoffs α} {law : EntryLaw α}
    {K : Set ℝ} {q height rate : ℝ} {power : ℝ → ℝ} {β D : ℝ}
    (hlocal : RemovalLocalLaw p law K q height rate power) (hβ : 0 < β) (hD : 0 < D) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (removedLaw p law n).real (diagonalGoodStarts K ((n : ℝ)^(-q)) height ((n : ℝ)^β))ᶜ
        ≤ C * (n : ℝ)^(-D) := by
  obtain ⟨C, hC, n₀, hlocal⟩ := hlocal
  refine ⟨C, hC, ?_⟩
  have hlogpow := ((isLittleO_log_rpow_rpow_atTop (power C) hβ).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hratio := hlogpow.const_mul C
  rw [mul_zero] at hratio
  have hlog : ∀ᶠ n : ℕ in atTop, C*D ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop (0 : ℕ),
    hratio.eventually (Iio_mem_nhds zero_lt_one), hlog] with n hn hnpos hratio hlog
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hNβ := Real.rpow_pos_of_pos hN β
  have hsmall : C * (Real.log n) ^ (power C) ≤ (n : ℝ)^β := by
    change C * ((Real.log n) ^ (power C) / (n : ℝ)^β) < 1 at hratio
    rw [← mul_div_assoc, div_lt_one hNβ] at hratio
    exact hratio.le
  have hscale : Real.exp (-(Real.log n)^2/C) ≤ (n : ℝ)^(-D) := by
    rw [Real.rpow_def_of_pos hN, Real.exp_le_exp]
    apply (div_le_iff₀ hC).2
    have hlogpos : 0 ≤ Real.log n := (mul_nonneg hC.le hD.le).trans hlog
    nlinarith only [mul_le_mul_of_nonneg_right hlog hlogpos]
  let bad : Set (UpperEntries n) := {x | ∃ E η i,
    InRectangle K (Real.rpow n (-q)) height E η ∧
      ‖diagonalResolvent x i E η‖ > C * Real.rpow (Real.log n) (power C)}
  have hsubset : (diagonalGoodStarts K ((n : ℝ)^(-q)) height ((n : ℝ)^β))ᶜ ⊆ bad := by
    intro x hx
    change ¬ (∀ u η (i : Fin n), InRectangle K ((n : ℝ)^(-q)) height u η →
      ‖diagonalResolvent x i u η‖ ≤ (n : ℝ)^β) at hx
    push Not at hx
    obtain ⟨u,η,i,hrect,hviol⟩ := hx
    exact ⟨u,η,i,hrect,hsmall.trans_lt hviol⟩
  exact (measureReal_mono (μ := removedLaw p law n) hsubset).trans
    (((hlocal n hn hnpos).2).trans (mul_le_mul_of_nonneg_left hscale hC.le))

private theorem eventually_entryApplicationScales {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) {q δ r : ℝ}
    (hr : 0 < r) (hδt : δ < (2-α)*p.ν)
    (hδq : (2-α)*p.ν + δ < q) (hδq' : 2*δ < q) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(2*δ) * (n : ℝ)^(-q) < r ∧
      (n : ℝ)^δ * (n : ℝ)^(-q) < gaussianTime p law n ∧
      gaussianTime p law n < (n : ℝ)^(-δ) * r := by
  let a := (2-α)*p.ν
  let b := (a+δ)/2
  have hb1 : δ < b := by dsimp [b, a]; linarith only [hδt]
  have hb2 : b < a := by dsimp [b, a]; linarith only [hδt]
  have hb : 0 < b-δ := sub_pos.mpr hb1
  have hc : 0 < q-2*δ := sub_pos.mpr hδq'
  have ht := eventually_gaussianTime_between_powers hα p law
    (lo := δ-q) (hi := -b) (by dsimp [a] at *; nlinarith only [hδq]) (by
      have h : a = -(α-2)*p.ν := by dsimp [a]; ring
      rw [← neg_lt_neg_iff]
      simpa only [neg_neg, ← neg_mul, ← h] using hb2)
  have hdecay₁ : Tendsto (fun n : ℕ => (n : ℝ)^(-(b-δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  have hdecay₂ : Tendsto (fun n : ℕ => (n : ℝ)^(-(q-2*δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht, hdecay₁.eventually (Iio_mem_nhds hr),
    hdecay₂.eventually (Iio_mem_nhds hr)] with n hn htime hsmall₁ hsmall₂
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rw [← Real.rpow_add hN, show 2*δ + -q = -(q-2*δ) by ring]
    exact hsmall₂
  constructor
  · rw [← Real.rpow_add hN, ← sub_eq_add_neg]
    exact htime.1
  · refine htime.2.trans ?_
    have hmul := mul_lt_mul_of_pos_left hsmall₁ (Real.rpow_pos_of_pos hN (-δ))
    rwa [← Real.rpow_add hN, show -δ + -(b-δ) = -b by ring] at hmul


/-- `estimatetij1201`: good removed starts and the deterministic Gaussian
entry estimate imply the simultaneous near-height bounds on the perturbed law. -/
theorem nearEntries_perturbed_of_gaussianEntryEstimate
    (hest : GaussianEntryEstimate) {α : ℝ} (hα : 0 < α) (ha₂ : α < 2)
    (p : Cutoffs α) (law : EntryLaw α) {lo hi q height rate : ℝ} {power : ℝ → ℝ}
    (hli : lo < hi) (hh : 0 < height) (hrate : 0 < rate)
    (hq : (2-α)*p.ν < q) (hq₁ : q < 1) (hboundary : BoundaryRegular α (Icc lo hi))
    (hlocal : RemovalLocalLaw p law (Icc lo hi) q height rate power)
    {lo' hi' : ℝ} (hlo : lo < lo') (_hmid : lo' < hi') (hhi : hi' < hi)
    {σ : ℝ} (hσ : 0 < σ) (_hσ₁ : σ < 1) : NearEntries (perturbedLaw p law) (Icc lo' hi') σ := by
  classical
  intro ε D hε hD
  let a := (2-α)*p.ν
  have ha : 0 < a := mul_pos (sub_pos.mpr ha₂) (p.ρ_pos.trans p.ρ_lt_ν)
  have hq₀ := ha.trans hq
  let β := min (ε/4) (q/2)
  let δ := min (min (ε/4) σ) (min (a/2) (min ((q-a)/2) ((1-q)/2)))
  have hβ : 0 < β := lt_min (by positivity) (half_pos hq₀)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) hσ)
    (lt_min (half_pos ha) (lt_min (half_pos (sub_pos.mpr hq)) (half_pos (sub_pos.mpr hq₁))))
  have hδσ : δ ≤ σ := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδqa : δ ≤ (q-a)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδq₁ : δ ≤ (1-q)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₁ : δ < 1 := by linarith only [hδq₁, hq₀]
  have hδa' : δ < a := by linarith only [hδa, ha]
  have hδq' : a+δ < q := by linarith only [hδqa, hq]
  have hδq : 2*δ < q := by linarith only [hδqa, ha]
  obtain ⟨L, hL, U, hU, H₀, hH₀, htrace⟩ := exists_stieltjes_im_bounds_of_boundaryRegular hli.le hboundary
  let H := min height H₀
  have hH : 0 < H := lt_min hh hH₀
  let r := min (min (lo'-lo) (hi-hi')) (min 1 H)
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)) (lt_min zero_lt_one hH)
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrH : r ≤ H := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨centers, hcover, hwindows⟩ := exists_finite_entryWindows hr
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Anorm, hAnorm, C, hC, Qtrace, hQtrace, hgoodTrace⟩ :=
    exists_traceGoodStarts_of_removalLocalLaw hα hlocal D hD
  obtain ⟨Qdiag, hQdiag, hgoodDiag⟩ := eventually_diagonalGoodStarts hlocal hβ hD
  let A := Anorm + 2/L + U + 3
  have hA₁ : Anorm ≤ A := by
    dsimp [A]
    linarith only [hU, div_pos (show 0 < (2 : ℝ) by norm_num) hL]
  have hA : 1 < A := hAnorm.trans_le hA₁
  have hAinv : 1 / A ≤ L/2 := by
    have hsmall : 2 / L ≤ A := by dsimp [A]; linarith only [hAnorm,hU]
    calc
      1 / A ≤ 1 / (2/L) := one_div_le_one_div_of_le (div_pos (by norm_num) hL) hsmall
      _ = L/2 := by field_simp
  have hAU : U+1 ≤ A := by
    dsimp [A]
    linarith only [hAnorm, div_pos (show 0 < (2 : ℝ) by norm_num) hL]
  obtain ⟨Q, hQ, nEst, hEst⟩ := hest δ D A H hδ hδ₁ hD hA hH
  have hscales := eventually_entryApplicationScales ⟨hα,ha₂⟩ p law hr hδa' hδq' hδq
  have herr : Tendsto (fun n : ℕ => C * (n : ℝ)^(-rate)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hrate).comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul C
    rwa [mul_zero] at h
  have hlarge : ∀ᶠ n : ℕ in atTop, 2/H ≤ (n : ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  let constant := (centers.card : ℝ) * Q + Qtrace + Qdiag
  have hconstant : 0 < constant := by
    dsimp [constant]
    have hnonneg := mul_nonneg (Nat.cast_nonneg centers.card) hQ.le
    linarith only [hnonneg, hQtrace, hQdiag]
  refine ⟨constant, hconstant, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop nEst, eventually_gt_atTop (1 : ℕ), hscales,
    herr.eventually (Iio_mem_nhds (lt_min (half_pos hL) zero_lt_one)), hlarge, hgoodTrace, hgoodDiag]
    with n hnEst hn₀ hsizes herr hlarge hgoodTrace hgoodDiag
  intro _
  have hN : 1 < (n : ℝ) := by exact_mod_cast hn₀
  have hNpos : 0 < (n : ℝ) := zero_lt_one.trans hN
  let low := (n : ℝ)^(-q)
  let t := gaussianTime p law n
  let B := (n : ℝ)^β
  let err := C * (n : ℝ)^(-rate)
  have hB : 1 < B := Real.one_lt_rpow hN hβ
  have hB' : B < 1/low := by
    dsimp [B,low]
    rw [one_div, Real.rpow_neg hNpos.le, inv_inv]
    exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith only [min_le_right (ε/4) (q/2), hq₀])
  have hlow : (n : ℝ)^(δ-1) ≤ low :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hδq₁, hq₁])
  have hlevels : (n : ℝ)^(δ-1) ≤ (n : ℝ)^(σ-1) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (sub_le_sub_right hδσ _)
  have hthreshold : (n : ℝ)^δ * B ≤ (n : ℝ)^ε := by
    dsimp [B]
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hδε,min_le_left (ε/4) (q/2),hε])
  let μ := removedLaw p law n
  let traceGood := traceGoodStarts (n := n) α (Icc lo hi) low height err Anorm
  let diagGood := diagonalGoodStarts (n := n) (Icc lo hi) low height B
  let good := traceGood ∩ diagGood
  have hgood : MeasurableSet good :=
    (isClosed_traceGoodStarts _ _ _ _ _ _).measurableSet.inter
      (isClosed_diagonalGoodStarts _ _ _ _).measurableSet
  let bad : Set (UpperEntries n) := {y | ∃ E η i j, E ∈ Icc lo' hi' ∧ 0 < η ∧
    (n : ℝ)^(σ-1) ≤ η ∧ (n : ℝ)^ε < ‖resolventEntry y i j E η‖}
  have hbad : MeasurableSet bad := (isOpen_entryFailure _ _ _).measurableSet
  let family (E : Icc lo' hi') : Set (UpperEntries n) := {y | ∃ u η i j,
    InRectangle (Icc (E.1-r/2) (E.1+r/2)) ((n : ℝ)^(δ-1)) (H-r/2) u η ∧
      (n : ℝ)^δ * B < ‖resolventEntry y i j u η‖}
  have hsubset : bad ⊆ ⋃ E ∈ centers, family E := by
    rintro y ⟨u,η,i,j,hu,hη,hη₀,hviol⟩
    have hηcap : η ≤ H-r/2 := by
      by_contra hh'
      have hHhalf : H/2 < η := by linarith only [hrH,lt_of_not_ge hh']
      have hres := norm_resolventEntry_le_inv_height y i j u hη
      have hmin : η⁻¹ ≤ 2/H := by
        calc
          _ ≤ (H/2)⁻¹ := (inv_le_inv₀ hη (half_pos hH)).2 hHhalf.le
          _ = _ := by field_simp
      exact (not_lt_of_ge (hres.trans (hmin.trans hlarge))) hviol
    obtain ⟨E,hE,hm⟩ := mem_iUnion₂.mp (hcover hu)
    exact mem_iUnion₂.mpr ⟨E,hE,u,η,i,j,⟨hm,hη,hlevels.trans hη₀,hηcap⟩,hthreshold.trans_lt hviol⟩
  have hfamily (x : UpperEntries n) (hx : x ∈ good) (E : Icc lo' hi') (hE : E ∈ centers) :
      (gaussianFrom x t).real (family E) ≤ Q * (n : ℝ)^(-D) := by
    have hframe := hwindows E hE
    have hregular : RegularAt x E.1 r low H A := by
      refine regularAt_of_mem_traceGoodStarts hx.1 hN.le hA₁ hA hframe le_rfl (min_le_left _ _) ?_
      intro u η hu
      obtain ⟨hl,hu'⟩ := htrace u (hframe hu.1) η ⟨hu.2.1, hu.2.2.2.trans (min_le_right _ _)⟩
      have hErrL : err < L/2 := (show err < min (L/2) 1 from herr).trans_le (min_le_left _ _)
      have hErrU : err ≤ 1 := ((show err < min (L/2) 1 from herr).trans_le (min_le_right _ _)).le
      exact ⟨by linarith only [hAinv,hl,hErrL], by linarith only [hu',hErrU,hAU]⟩
    refine hEst n hnEst (by omega) x E.1 r low t B hr hr₁ hlow hsizes.1 hsizes.2.1 hsizes.2.2
      hregular hB hB' ?_
    intro u η i hu
    exact hx.2 u η i ⟨hframe hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.trans (min_le_left _ _)⟩
  have hab (x : UpperEntries n) (hx : x ∈ good) :
      (gaussianFrom x t).real bad ≤ (centers.card : ℝ) * Q * (n : ℝ)^(-D) := by
    calc
      _ ≤ (gaussianFrom x t).real (⋃ E ∈ centers, family E) :=
        measureReal_mono (μ := gaussianFrom x t) hsubset (measure_ne_top _ _)
      _ ≤ ∑ E ∈ centers, (gaussianFrom x t).real (family E) :=
        measureReal_biUnion_finset_le centers family
      _ ≤ ∑ _E ∈ centers, Q * (n : ℝ)^(-D) := Finset.sum_le_sum (hfamily x hx)
      _ = _ := by simp [mul_assoc, nsmul_eq_mul]
  have hbadGood : μ.real goodᶜ ≤ (Qtrace+Qdiag) * (n : ℝ)^(-D) := by
    change μ.real (traceGood ∩ diagGood)ᶜ ≤ _
    rw [compl_inter, add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hgoodTrace hgoodDiag)
  rw [perturbedLaw_eq_gaussianMixture]
  change (gaussianMixture μ t).real bad ≤ _
  have hnonneg : 0 ≤ (centers.card : ℝ) * Q * (n : ℝ)^(-D) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ.le) (Real.rpow_nonneg hNpos.le _)
  exact (gaussianMixture_real_le_of_good μ t hgood hbad hnonneg hab).trans (by
    dsimp [constant]
    rw [add_mul,add_mul]
    linarith only [hbadGood])

end LevyProbe
