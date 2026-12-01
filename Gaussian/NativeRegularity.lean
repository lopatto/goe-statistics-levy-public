module

public import Gaussian.RegularTrace
public import Gaussian.SubordinatePoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-! The deterministic interior window in the Gaussian perturbation estimates. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

/-- `gijtgi`: the closed input rectangle used for the characteristic argument. -/
def characteristicInput (E₀ r η₀ : ℝ) : Set ℂ :=
  {w | w.re ∈ Icc (E₀-r) (E₀+r) ∧ w.im ∈ Icc η₀ 1}

/-- `gijtgi`: the strict interior version of the input rectangle. -/
def characteristicInputInterior (E₀ r η₀ : ℝ) : Set ℂ :=
  {w | w.re ∈ Ioo (E₀-r) (E₀+r) ∧ w.im ∈ Ioo η₀ 1}

private theorem isClosed_characteristicInput (E₀ r η₀ : ℝ) :
    IsClosed (characteristicInput E₀ r η₀) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

private theorem isOpen_characteristicInputInterior (E₀ r η₀ : ℝ) :
    IsOpen (characteristicInputInterior E₀ r η₀) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem characteristicInputInterior_subset (E₀ r η₀ : ℝ) :
    characteristicInputInterior E₀ r η₀ ⊆ characteristicInput E₀ r η₀ :=
  fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩

/-- `gijtgi`: a continuous characteristic that begins in the input window
and lies inside whenever it lies in the closure cannot leave the window. -/
theorem characteristicInput_of_top_mem {E₀ r η₀ high : ℝ}
    {f : ℝ → ℂ} (hhigh : 0 < high)
    (hcont : ContinuousOn f (Ioc 0 high)) (hstart : f high ∈ characteristicInput E₀ r η₀)
    (htighten : ∀ t ∈ Ioc 0 high, f t ∈ characteristicInput E₀ r η₀ →
      f t ∈ characteristicInputInterior E₀ r η₀) :
    ∀ t ∈ Ioc 0 high, f t ∈ characteristicInput E₀ r η₀ := by
  have hpre := isPreconnected_Ioc.image f hcont
  have hdisj : Disjoint (characteristicInputInterior E₀ r η₀)
      (characteristicInput E₀ r η₀)ᶜ :=
    disjoint_compl_right.mono_left (characteristicInputInterior_subset E₀ r η₀)
  have hcover : f '' Ioc 0 high ⊆
      characteristicInputInterior E₀ r η₀ ∪ (characteristicInput E₀ r η₀)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht' : f t ∈ characteristicInput E₀ r η₀
    · exact Or.inl (htighten t ht ht')
    · exact Or.inr ht'
  have hhit : ((f '' Ioc 0 high) ∩ characteristicInputInterior E₀ r η₀).Nonempty :=
    ⟨f high, ⟨high, ⟨hhigh, le_rfl⟩, rfl⟩, htighten high ⟨hhigh, le_rfl⟩ hstart⟩
  have hsubset := hpre.subset_left_of_subset_union (isOpen_characteristicInputInterior E₀ r η₀)
    (isClosed_characteristicInput E₀ r η₀).isOpen_compl hdisj hcover hhit
  intro t ht
  exact characteristicInputInterior_subset E₀ r η₀ (hsubset ⟨t, ht, rfl⟩)

/-- `gijtgi`: continuity of the full characteristic at fixed real energy. -/
theorem continuousOn_subordinatePoint_fixedEnergy {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s : ℝ} (hs : 0 < s) (E : ℝ) :
    ContinuousOn (subordinatePoint x s E) (Ioi 0) :=
  (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).add
    (continuousOn_const.mul (continuousOn_freeStieltjes_fixedEnergy hn x hs E))


/-- `gijtgi`: the trace of the finite comparison resolvent is bounded by
the average of the absolute values of its poles. -/
theorem freeStieltjes_norm_le_sum_comparisonDenominator {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ‖freeStieltjes x s E η‖ ≤ (n : ℝ)⁻¹ * (∑ i, ‖comparisonDenominator x s E η i‖) := by
  rw [freeStieltjes_eq_stieltjesVector_subordinatePoint hn x hs hη]
  unfold stieltjesVector
  rw [norm_mul, norm_inv, Complex.norm_natCast, Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold comparisonDenominator subordinatePoint
  rw [mul_comm Complex.I (η : ℂ)]
  simp only [sub_add_eq_sub_sub]

private def nativeLogBound (A : ℝ) (n : ℕ) : ℝ :=
  2 + 2 * A + 5 * A * Real.log n

private theorem eventually_nativeSmall {δ κ A : ℝ} (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      Real.rpow n (-δ) * nativeLogBound A n < κ / 2 ∧
      Real.rpow n (-δ) < κ * (1-κ) / 2 ∧ Real.rpow n (-δ) * A < 1 := by
  have hp : Tendsto (fun n : ℕ => Real.rpow n (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n * Real.rpow n (-δ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [Function.comp_apply, Real.rpow_neg hn₀, div_eq_mul_inv]
  have hk : Tendsto (fun n : ℕ => Real.rpow n (-δ) * nativeLogBound A n) atTop (𝓝 0) := by
    have h := (hp.mul_const (2+2*A)).add (hl.const_mul (5*A))
    simp only [zero_mul, mul_zero, add_zero] at h
    apply h.congr
    intro n
    unfold nativeLogBound
    ring
  have hA := hp.mul_const A
  rw [zero_mul] at hA
  filter_upwards [eventually_ge_atTop (2 : ℕ), hk.eventually (Iio_mem_nhds (half_pos hκ)),
    hp.eventually (Iio_mem_nhds (half_pos (mul_pos hκ (sub_pos.mpr hκ₁)))),
    hA.eventually (Iio_mem_nhds zero_lt_one)] with n hn hl hk hA
  exact ⟨hn, hl, hk, hA⟩

/-- `gijtgi`: initial regularity implies the deterministic BHY bounds on the
entire native output window, by continuation along the finite characteristic. -/
theorem deterministicGaussianLaw_with_characteristicInput :
    ∀ δ κ A : ℝ, 0 < δ → 0 < κ → κ < 1 → 1 < A →
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
        ∀ (x : UpperEntries n) (E₀ r η₀ s : ℝ),
          0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
          Real.rpow n (2*δ)*η₀ < r → RegularAt x E₀ r η₀ 1 A →
          Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
          ∀ E η, InRectangle (Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r)) 0 (1-κ*r) E η →
            subordinatePoint x s E η ∈ characteristicInput E₀ r η₀ ∧
            (n : ℝ)⁻¹*(∑ i, ‖comparisonDenominator x s E η i‖) ≤ C*Real.log n ∧
              1/C ≤ (freeStieltjes x s E η).im ∧ (freeStieltjes x s E η).im ≤ C := by
  intro δ κ A hδ hκ hκ₁ hA
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (2 + 2*A) / Real.log 2 + 5*A + A + 1
  have hC' : A ≤ C := by
    dsimp only [C]
    linarith [div_pos (show 0 < 2+2*A by linarith) hlog₂]
  have hC : 0 < C := hA₀.trans_le hC'
  obtain ⟨n₀, hcut⟩ := eventually_atTop.mp (eventually_nativeSmall (A := A) hδ hκ hκ₁)
  refine ⟨C, hC, n₀, ?_⟩
  intro n hn hn₀ x E₀ r η₀ s hr hr₁ hη₀ _hscale hreg hs₀ hs₁ E η hout
  obtain ⟨hn₂, hsmallLog, hsmallStart, hsmallA⟩ := hcut n hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn₀⟩⟩
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let a := Real.rpow n (-δ)
  have ha : 0 < a := Real.rpow_pos_of_pos hN _
  have haA : A < Real.rpow n δ := by
    rw [show Real.rpow n δ = 1/a by simp [a, Real.rpow_neg hN.le], lt_div_iff₀ ha]
    simpa [a, mul_comm] using hsmallA
  have hη₀pos : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hsA : A * η₀ ≤ s := (mul_le_mul_of_nonneg_right haA.le hη₀pos.le).trans hs₀
  have hs : 0 < s := (mul_pos hA₀ hη₀pos).trans_le hsA
  let high := 1 - κ*r
  have hhigh_lo : 1 - κ ≤ high := by
    dsimp [high]
    linarith [mul_le_mul_of_nonneg_left hr₁ hκ.le]
  have hhigh : 0 < high := (sub_pos.mpr hκ₁).trans_le hhigh_lo
  have ha_small : a < 1-κ := by
    have h := mul_lt_mul_of_pos_right hκ₁ (sub_pos.mpr hκ₁)
    change a < _ at hsmallStart
    linarith
  have hη₀high : η₀ < high := by
    have hηs : η₀ ≤ s := le_trans (by nlinarith) hsA
    have hs_a : s ≤ a := hs₁.trans (mul_le_of_le_one_right ha.le hr₁)
    exact (hηs.trans hs_a).trans_lt (ha_small.trans_le hhigh_lo)
  have hshift {t : ℝ} (ht : 0 < t) :
      let w := subordinatePoint x s E t
      (w.re = E + s * (freeStieltjes x s E t).re) ∧
        w.im = t + s * (freeStieltjes x s E t).im ∧ t ≤ w.im := by
    have h := (freeStieltjes_isSubordination hn₀ x (E := E) hs.le ht).1
    exact ⟨subordinatePoint_re x s E t, subordinatePoint_im x s E t, by
      rw [subordinatePoint_im]
      exact le_add_of_nonneg_right (mul_nonneg hs.le h.le)⟩
  have hinner (t : ℝ) (ht : t ∈ Ioc 0 high)
      (hb : s * ‖freeStieltjes x s E t‖ < κ*r) :
      (subordinatePoint x s E t).re ∈ Ioo (E₀-r) (E₀+r) ∧
        (subordinatePoint x s E t).im < 1 := by
    obtain ⟨hwre, hwim, _⟩ := hshift ht.1
    have hbound_re := Complex.abs_re_le_norm (freeStieltjes x s E t)
    have hbound_im := Complex.abs_im_le_norm (freeStieltjes x s E t)
    have hleft := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hbound_re) hs.le
    have hright := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound_re) hs.le
    have hup := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound_im) hs.le
    obtain ⟨hloE, hhiE⟩ := hout.1
    rw [hwre, hwim]
    have ht' : t ≤ high := ht.2
    dsimp [high] at ht'
    simp only [mul_neg] at hleft
    constructor
    · exact ⟨by linarith, by linarith⟩
    · linarith
  have hstart : subordinatePoint x s E high ∈ characteristicInput E₀ r η₀ := by
    have hpre : a / high < κ / 2 := by
      apply (div_lt_iff₀ hhigh).2
      calc
        a < κ * (1-κ) / 2 := hsmallStart
        _ = κ / 2 * (1-κ) := by ring
        _ ≤ κ / 2 * high := mul_le_mul_of_nonneg_left hhigh_lo (half_pos hκ).le
    have hb : s * ‖freeStieltjes x s E high‖ < κ*r := by
      calc
        _ ≤ s * high⁻¹ := mul_le_mul_of_nonneg_left
          (freeStieltjes_norm_le_inv_height hn₀ x hs.le hhigh) hs.le
        _ ≤ a * r * high⁻¹ := mul_le_mul_of_nonneg_right hs₁ (inv_nonneg.mpr hhigh.le)
        _ = (a / high) * r := by rw [div_eq_mul_inv, mul_right_comm]
        _ < _ := mul_lt_mul_of_pos_right (hpre.trans (half_lt_self hκ)) hr
    have hint := hinner high ⟨hhigh, le_rfl⟩ hb
    exact ⟨Ioo_subset_Icc_self hint.1, hη₀high.le.trans (hshift hhigh).2.2, hint.2.le⟩
  have hclosed (t : ℝ) (ht : t ∈ Ioc 0 high)
      (hw : subordinatePoint x s E t ∈ characteristicInput E₀ r η₀) :
      (n : ℝ)⁻¹ * (∑ i, ‖comparisonDenominator x s E t i‖) ≤ nativeLogBound A n ∧
      1/A < (freeStieltjes x s E t).im ∧ (freeStieltjes x s E t).im ≤ A := by
    let w := subordinatePoint x s E t
    have hpos : 0 < w.im := hη₀pos.trans_le hw.2.1
    have harg : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := by
      exact Complex.re_add_im w
    have htrace : freeStieltjes x s E t = traceResolvent x w.re w.im := by
      rw [traceResolvent_eq_stieltjesVector, harg]
      exact freeStieltjes_eq_stieltjesVector_subordinatePoint hn₀ x hs.le ht.1
    have hval := hreg.2.2 w.re w.im ⟨hw.1, hpos, hw.2.1, hw.2.2⟩
    have hsum := average_inversePole_norm_le_of_im_le (eigenvalue x) w.re A hpos hw.2.2
      (fun u hu => by
        rw [← traceResolvent_eq_stieltjesVector]
        exact (hreg.2.2 _ _ ⟨hw.1, hpos.trans_le hu.1, hw.2.1.trans hu.1, hu.2⟩).2)
    rw [Fintype.card_fin, harg] at hsum
    have hpole (i : Fin n) :
        comparisonDenominator x s E t i = inversePole (eigenvalue x) w i := by
      unfold comparisonDenominator inversePole
      rw [mul_comm Complex.I (t : ℂ)]
      simp only [w, subordinatePoint, sub_add_eq_sub_sub]
    have hlog : Real.log (1/w.im) ≤ Real.log n := by
      apply Real.log_le_log (one_div_pos.mpr hpos)
      have hlow : (n : ℝ)⁻¹ ≤ w.im := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : -1 ≤ δ - 1)).trans
          (hη₀.trans hw.2.1)
      rw [one_div, ← inv_inv (n : ℝ)]
      exact (inv_le_inv₀ hpos (inv_pos.mpr hN)).2 hlow
    refine ⟨?_, ?_⟩
    · simp_rw [hpole]
      exact hsum.trans (by unfold nativeLogBound; nlinarith)
    · simpa only [htrace] using hval
  have hmem := characteristicInput_of_top_mem hhigh
    ((continuousOn_subordinatePoint_fixedEnergy hn₀ x hs E).mono fun _ ht => ht.1) hstart
    (fun t ht hw => by
      obtain ⟨havg, him, _⟩ := hclosed t ht hw
      have hnorm : ‖freeStieltjes x s E t‖ ≤ nativeLogBound A n := by
        exact (freeStieltjes_norm_le_sum_comparisonDenominator hn₀ x hs.le ht.1).trans havg
      have hb : s * ‖freeStieltjes x s E t‖ < κ*r := by
        calc
          _ ≤ a*r * ‖freeStieltjes x s E t‖ := mul_le_mul_of_nonneg_right hs₁ (norm_nonneg _)
          _ ≤ a*r * nativeLogBound A n := mul_le_mul_of_nonneg_left hnorm (mul_nonneg ha.le hr.le)
          _ = (a * nativeLogBound A n) * r := mul_right_comm _ _ _
          _ < _ := mul_lt_mul_of_pos_right (hsmallLog.trans (half_lt_self hκ)) hr
      have hint := hinner t ht hb
      have hheight : η₀ < (subordinatePoint x s E t).im := by
        have htup := mul_lt_mul_of_pos_left him hs
        have hsη : η₀ ≤ s * (1 / A) := by
          rw [mul_one_div, le_div_iff₀ hA₀]
          simpa [mul_comm] using hsA
        rw [subordinatePoint_im]
        exact (hsη.trans_lt htup).trans_le (le_add_of_nonneg_left ht.1.le)
      exact ⟨hint.1, hheight, hint.2⟩)
  have ht : η ∈ Ioc 0 high := ⟨hout.2.1, hout.2.2.2⟩
  obtain ⟨havg, hlo, hhi⟩ := hclosed η ht (hmem η ht)
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn₂)
  have hterm : 2 + 2*A ≤ (2+2*A) / Real.log 2 * Real.log n := by
    calc
      _ = (2+2*A) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogn (by positivity)
  have hlog : nativeLogBound A n ≤ C * Real.log n := by
    dsimp only [C, nativeLogBound]
    nlinarith [mul_nonneg (show 0 ≤ A+1 by positivity) (hlog₂.le.trans hlogn)]
  exact ⟨hmem η ht, havg.trans hlog, (one_div_le_one_div_of_le hA₀ hC').trans hlo.le, hhi.trans hC'⟩

/-- `gijtgi`: the deterministic bounds on the native Gaussian window. -/
theorem deterministicGaussianLaw : DeterministicGaussianLaw := by
  intro δ κ A hδ hκ hκ₁ hA
  obtain ⟨C,hC,n₀,h⟩ := deterministicGaussianLaw_with_characteristicInput δ κ A hδ hκ hκ₁ hA
  refine ⟨C,hC,n₀,?_⟩
  intro n hn hn₀ x E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ E η hout
  exact (h n hn hn₀ x E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ E η hout).2

end LevyProbe
