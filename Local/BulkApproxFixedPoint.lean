module

public import Local.BulkScalarFluctuation
public import Local.BulkDenominatorRates
public import Limiting.ScalarLipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Approximate scalar fixed-point equations for the actual bulk removal matrix. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

private theorem norm_average_bulkScalarInput_map_sub_le {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (i : Fin n)
    (E η : ℝ) (hη : 0 < η) (T : ℂ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ u v, sector (α/2) u → sector (α/2) v → ‖T u-T v‖ ≤ C*‖u-v‖) :
    let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
    let G := Measure.pi fun _ : ActiveSites (insert i ∅) => gaussianReal 0 1
    let Y := bulkDiagonalPowerMean p law i E η (α/2)
    ‖(∫ m, ∫ g, T (bulkScalarInput p i E η m g) ∂G ∂Q)-T Y‖ ≤
      C*(∫ m, ∫ g, ‖bulkScalarInput p i E η m g-Y‖ ∂G ∂Q) := by
  intro Q G Y
  let M := PairedMinorEntries i
  let J := ActiveSites (insert i ∅)
  let P := Q.prod G
  let W (v : M × (J → ℝ)) := bulkScalarInput p i E η v.1 v.2
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  let _ : IsProbabilityMeasure G := by dsimp only [G]; infer_instance
  let _ : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let Z := {w : ℂ | sector (α/2) w}
  have hLip : LipschitzOnWith ⟨C,hC⟩ T Z := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    exact fun u hu v hv => hL u v hu hv
  have hW (v : M × (J → ℝ)) : W v ∈ Z := sector_bulkScalarInput hα p i E η hη v.1 v.2
  have hY : Y ∈ Z := sector_bulkDiagonalPowerMean p law i E η (α/2) hη (half_pos hα.1)
    (by linarith [hα.2])
  have hMeasW : Measurable W := measurable_bulkScalarInput hα p i E η hη
  have hMeas : Measurable (fun v : M × (J → ℝ) => T (W v)) :=
    hLip.continuousOn.domRestrict.measurable.comp (hMeasW.subtype_mk (h := hW))
  have hIntW : Integrable W P := integrable_bulkScalarInput hα p i Q E η hη
  have hIntWdiff : Integrable (fun v => ‖W v-Y‖) P := (hIntW.sub (integrable_const Y)).norm
  have hIntT : Integrable (fun v => T (W v)) P := by
    refine ((hIntWdiff.const_mul C).add (integrable_const ‖T Y‖)).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    calc
      _ ≤ ‖T (W v)-T Y‖ + ‖T Y‖ := by simpa only [sub_add_cancel] using norm_add_le (T (W v)-T Y) (T Y)
      _ ≤ _ := add_le_add (hL _ _ (hW v) hY) le_rfl
  have hIntTdiff : Integrable (fun v => T (W v)-T Y) P := hIntT.sub (integrable_const _)
  have hEq : (∫ v, T (W v)-T Y ∂P) = (∫ v, T (W v) ∂P)-T Y := by
    have hOne : P.real (univ : Set (M × (J → ℝ))) = 1 := by
      rw [Measure.real,measure_univ]
      exact ENNReal.toReal_one
    rw [integral_sub hIntT (integrable_const _), integral_const, hOne, one_smul]
  change ‖(∫ m, ∫ g, T (W (m,g)) ∂G ∂Q)-T Y‖ ≤ C*(∫ m, ∫ g, ‖W (m,g)-Y‖ ∂G ∂Q)
  rw [← integral_prod _ hIntT, ← integral_prod _ hIntWdiff, ← hEq]
  calc
    _ ≤ ∫ v, ‖T (W v)-T Y‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ v, C*‖W v-Y‖ ∂P :=
      integral_mono hIntTdiff.norm (hIntWdiff.const_mul C) fun v => hL _ _ (hW v) hY
    _ = _ := integral_const_mul ..

private theorem integral_rotated_diagonal_power_coupled_eq_bulkMean {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η q : ℝ) (hη : 0 < η) :
    (∫ x, (-Complex.I*diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η)^(q : ℂ)
      ∂coupledUpperPairs law n) = bulkDiagonalPowerMean p law i E η q := by
  unfold bulkDiagonalPowerMean shiftedPower
  simp only [Complex.ofReal_zero, add_zero]
  have hMap : MeasurePreserving (removedFromPairs p.toRemovalCutoff (n := n))
      (coupledUpperPairs law n) (removedLaw p law n) :=
    ⟨measurable_removedFromPairs p.toRemovalCutoff n,map_coupledUpperPairs_removed p.toRemovalCutoff law n⟩
  have hF : Measurable (fun x : UpperEntries n => (-Complex.I*diagonalResolvent x i E η)^(q : ℂ)) := by
    simpa only [shiftedPower,Complex.ofReal_zero,add_zero] using
      (continuous_shiftedPower_diagonal i E η q 0 hη le_rfl).measurable
  rw [← integral_map hMap.measurable.aemeasurable hF.aestronglyMeasurable, hMap.map_eq]

private theorem norm_mean_removedStableDiagonalPower_diff_le_integral {α : ℝ}
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (i : Fin n) (E η q : ℝ)
    (hη : 0 < η) (hq : 0 ≤ q) :
    let P := coupledUpperPairs law n
    let f := fun x => (removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ)
    let g := fun x => (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ)
    ‖(∫ x, f x ∂P)-(∫ x, g x ∂P)‖ ≤ ∫ x, ‖f x-g x‖ ∂P := by
  intro P f g
  have hm (F : (UpperIndex n → ℝ × ℝ) → ℂ) (hF : Measurable F) :
      Measurable (fun x => cavityDenominator E η (F x)) := by
    unfold cavityDenominator
    exact measurable_const.mul (measurable_const.add hF)
  have hrem := hm _ (measurable_activeRemovedCavitySum p.toRemovalCutoff ∅ i E η hη.ne')
  have hstab := hm _ (measurable_activeStableCavitySum p.toRemovalCutoff ∅ i E η hη.ne')
  have hgood (x : UpperIndex n → ℝ × ℝ) :=
    mem_cavityDenominatorsGood_of_height p.toRemovalCutoff x ∅ i E η η hη le_rfl
  have hf : Integrable f P :=
    integrable_cpow_neg_of_re_ge P hrem hq hη fun x => (hgood x).1
  have hg : Integrable g P :=
    integrable_cpow_neg_of_re_ge P hstab hq hη fun x => (hgood x).2.1
  rw [← integral_sub hf hg]
  exact norm_integral_le_integral_norm _

private theorem one_le_size_mul_height_sq {n : ℕ} (hn : 0 < n) {ϖ η : ℝ}
    (hϖ : ϖ < 1/2) (hFloor : (n : ℝ)^(-ϖ) ≤ η) :
    1 ≤ (n : ℝ)*η^2 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnExp : 1 ≤ (n : ℝ)^(1-2*ϖ) := Real.one_le_rpow hn₁ (by linarith)
  calc
    _ ≤ (n : ℝ)^(1-2*ϖ) := hnExp
    _ = (n : ℝ)*((n : ℝ)^(-ϖ))^2 := by
      rw [← Real.rpow_mul_natCast hnR.le, show (-ϖ)*((2 : ℕ) : ℝ) = -(2*ϖ) by
        norm_num
        ring,
        sub_eq_add_neg, Real.rpow_add hnR, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hnR.le _) hFloor _) hnR.le

/-- `approxfixedpoint`: the approximate scalar equations for the actual bulk
diagonal means, using the exact two convergence rates and scalar Lipschitz powers. -/
theorem eventually_bulkApproxFixedPoint {α ϖ high : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (hHigh : 0 < high) (p : Cutoffs α) (law : EntryLaw α) :
    ∃ C > 0, ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (E η : ℝ),
      0 < η → (n : ℝ)^(-ϖ) ≤ η → η ≤ high →
      (coupledUpperPairs law n).real
        (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ((Real.log n)^(-30/(α-1))))ᶜ ≤ (n : ℝ)^(-10 : ℝ) →
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      let X := bulkDiagonalPowerMean p law i E η 1
      let Y := bulkDiagonalPowerMean p law i E η (α/2)
      let e := (Real.log n)^(100/(α-1))*(((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-2*removalComparisonExponent p.toRemovalCutoff))
      ‖Y-phi α z Y‖ ≤ C*(1+L*‖z‖^(-α))*e ∧
        ‖X-psi α z Y‖ ≤ C*(1+L*‖z‖^(-1-α/2))*e := by
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1,hα.2⟩
  have hp₀ : 0 < α/2 := half_pos hα'.1
  have hp₁ : α/2 ≤ 1 := by linarith [hα.2]
  obtain ⟨L,hL,hMap⟩ := scalarMapping_lipschitz hα.1 hα.2
  obtain ⟨C,hC,hW⟩ := eventually_integral_norm_bulkScalarInput_sub_mean_le hα'
  refine ⟨C+12,by positivity,L,hL,?_⟩
  filter_upwards [hW, eventually_removedDiagonalPower_mean_sub_le hα hϖ hHigh p law,
    eventually_removedStableDiagonalPower_diff_le hα hϖ p law,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with n hW hDiag hStable hLog
  intro i E η hη hFloor hUpper hBad z X Y e
  let P := coupledUpperPairs law n
  let A := ((n : ℝ)*η^2)^(-α/8)
  let B := (n : ℝ)^(-2*removalComparisonExponent p.toRemovalCutoff)
  let D := (Real.log n)^(100/(α-1))
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => law.joint
  let G := Measure.pi fun _ : ActiveSites (insert i ∅) => gaussianReal 0 1
  let W := bulkScalarInput p i E η
  let _ : IsProbabilityMeasure law.joint := law.probability
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hD₀ : 0 ≤ D := Real.rpow_nonneg (zero_le_one.trans hLog) _
  have hA₀ : 0 ≤ A := by positivity
  have hB₀ : 0 ≤ B := by positivity
  have hScale : (n : ℝ)^(-α/4)*η^(-α/2) ≤ A := by
    have hEq : (n : ℝ)^(-α/4)*η^(-α/2) = ((n : ℝ)*η^2)^(-α/4) := by
      rw [Real.mul_rpow hnR.le (sq_nonneg η), ← Real.rpow_natCast_mul hη.le]
      congr 2
      ring
    rw [hEq]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_size_mul_height_sq hn hϖ hFloor)
      (by linarith [hα'.1])
  have hLogD : (Real.log n)^2 ≤ D := by
    rw [← Real.rpow_ofNat (Real.log n) 2]
    apply Real.rpow_le_rpow_of_exponent_le hLog
    apply (le_div_iff₀ (sub_pos.mpr hα.1)).mpr
    linarith [hα.2]
  have hLogDiag : (Real.log n)^(70/(α-1)) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hLog (div_le_div_of_nonneg_right (by norm_num) (sub_nonneg.mpr hα.1.le))
  have hFluct : (∫ m, ∫ g, ‖W m g-Y‖ ∂G ∂Q) ≤ C*D*A := by
    refine (hW p law i E η hη).trans ?_
    calc
      _ = (C*(Real.log n)^2)*((n : ℝ)^(-α/4)*η^(-α/2)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hLogD hC.le) hScale (by positivity) (by positivity)
  have hDenom (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
      ‖bulkDiagonalPowerMean p law i E η q -
        ∫ x, (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P‖ ≤ 3*D*A + 9*D*B := by
    let I := ∫ x, (removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P
    have h1 := hDiag i E η q hFloor hUpper hq hq₁ hBad
    rw [integral_rotated_diagonal_power_coupled_eq_bulkMean p law i E η q hη] at h1
    have h2 := (norm_mean_removedStableDiagonalPower_diff_le_integral p law i E η q hη hq).trans
      (hStable i E η q hFloor hq hq₁ hBad)
    have h1' : ‖bulkDiagonalPowerMean p law i E η q-I‖ ≤ 3*D*A :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogDiag (by norm_num)) hA₀)
    calc
      _ ≤ ‖bulkDiagonalPowerMean p law i E η q-I‖+
        ‖I-(∫ x, (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P)‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (bulkDiagonalPowerMean p law i E η q-I)
            (I-(∫ x, (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P))
      _ ≤ _ := add_le_add h1' h2
  have hGamma := integral_cavityStableDenominator_eq_phi_psi hα' p law hn ∅ i E η hη
  have hpMean : ‖Y-(∫ m, ∫ g, phi α z (W m g) ∂G ∂Q)‖ ≤ 3*D*A+9*D*B := by
    have h := hDenom (α/2) hp₀.le hp₁
    have hg := hGamma.1
    change (∫ x, (stableDiagonalDenominator p x i E η)^(-(α/2 : ℝ) : ℂ) ∂P) =
      ∫ m, ∫ g, phi α z (W m g) ∂G ∂Q at hg
    rwa [hg] at h
  have hψMean : ‖X-(∫ m, ∫ g, psi α z (W m g) ∂G ∂Q)‖ ≤ 3*D*A+9*D*B := by
    have h := hDenom 1 zero_le_one le_rfl
    have hg := hGamma.2
    change (∫ x, (stableDiagonalDenominator p x i E η)^(-(1 : ℝ) : ℂ) ∂P) =
      ∫ m, ∫ g, psi α z (W m g) ∂G ∂Q at hg
    rwa [hg] at h
  have hCombine (J V U : ℂ) (c : ℝ) (hc : 0 ≤ c)
      (hUV : ‖U-V‖ ≤ 3*D*A+9*D*B) (hVJ : ‖V-J‖ ≤ c*(C*D*A)) :
      ‖U-J‖ ≤ (C+12)*(1+c)*e := by
    have he : e = D*(A+B) := rfl
    calc
      _ ≤ ‖U-V‖+‖V-J‖ := by simpa only [sub_add_sub_cancel] using norm_add_le (U-V) (V-J)
      _ ≤ (3*D*A+9*D*B)+c*(C*D*A) := add_le_add hUV hVJ
      _ ≤ _ := by
        rw [he]
        have h₁ : 0 ≤ D*A := mul_nonneg hD₀ hA₀
        have h₂ : 0 ≤ D*B := mul_nonneg hD₀ hB₀
        nlinarith only [h₁,h₂,mul_nonneg hc h₁,mul_nonneg hc h₂,mul_nonneg hC.le h₁,
          mul_nonneg hC.le h₂,mul_nonneg hc (mul_nonneg hC.le h₂)]
  constructor
  · have hc : 0 ≤ L*‖z‖^(-α) := by positivity
    have h := norm_average_bulkScalarInput_map_sub_le hα' p law i E η hη (phi α z) hc
      (fun u v hu hv => (hMap hz hu hv).1)
    exact hCombine _ _ _ _ hc hpMean (h.trans (mul_le_mul_of_nonneg_left hFluct hc))
  · have hc : 0 ≤ L*‖z‖^(-1-α/2) := by positivity
    have h := norm_average_bulkScalarInput_map_sub_le hα' p law i E η hη (psi α z) hc
      (fun u v hu hv => (hMap hz hu hv).2)
    exact hCombine _ _ _ _ hc hψMean (h.trans (mul_le_mul_of_nonneg_left hFluct hc))


private theorem eventually_bulkLogRate_le {α ϖ κ K a : ℝ} (hα : α ∈ Ioo 1 2)
    {b : ℝ} (hκ₁ : κ < α*(1-2*ϖ)/8) (hκ₂ : κ < b) (hK : 0 < K) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      K*(Real.log n)^(100/(α-1))*(((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-b)) ≤
        a*(n : ℝ)^(-κ) := by
  let u := α*(1-2*ϖ)/8
  let d := min (u-κ) (b-κ)
  let k := 100/(α-1)
  have hd : 0 < d := lt_min (sub_pos.mpr hκ₁) (sub_pos.mpr hκ₂)
  have hSmall := (isLittleO_log_rpow_rpow_atTop k hd).bound (show 0 < a/(2*K) by positivity)
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNat.eventually hSmall, hNat.eventually_ge_atTop (1 : ℝ)] with n hSmall hN
  intro η hη hHeight
  have hn : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have hLog : 0 ≤ Real.log n := Real.log_nonneg hN
  have hLogSmall : (Real.log n)^k ≤ a/(2*K)*(n : ℝ)^d := by
    have h : ‖(Real.log n)^k‖ ≤ (a/(2*K))*‖(n : ℝ)^d‖ := hSmall
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLog _), Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
      using h
  have hHeight' : (n : ℝ)^(1-2*ϖ) ≤ (n : ℝ)*η^2 := by
    calc
      _ = (n : ℝ)*((n : ℝ)^(-ϖ))^2 := by
        rw [← Real.rpow_mul_natCast hn.le, show (-ϖ)*((2 : ℕ) : ℝ) = -(2*ϖ) by
        norm_num
        ring,
          sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hHeight _) hn.le
  have hu : ((n : ℝ)*η^2)^(-α/8) ≤ (n : ℝ)^(-u) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hHeight' (by linarith [hα.1])).trans_eq ?_
    rw [← Real.rpow_mul hn.le]
    dsimp only [u]
    congr 1
    ring
  have hud : κ+d ≤ u := by
    have hd' : d ≤ u-κ := min_le_left _ _
    linarith only [hd']
  have hbd : κ+d ≤ b := by
    have hd' : d ≤ b-κ := min_le_right _ _
    linarith only [hd']
  have hRates : ((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-b) ≤
      2*(n : ℝ)^(-(κ+d)) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hud)
    have h2 := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hbd)
    linarith only [hu.trans h1,h2]
  calc
    _ ≤ K*(a/(2*K)*(n : ℝ)^d)*(2*(n : ℝ)^(-(κ+d))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hLogSmall hK.le) hRates (by positivity) (by positivity)
    _ = a*((n : ℝ)^d*(n : ℝ)^(-(κ+d))) := by field_simp [hK.ne']
    _ = _ := by rw [← Real.rpow_add hn, show d+ -(κ+d) = -κ by ring]

/-- `approxfixedpoint`: on a window bounded away from zero, both errors are
eventually smaller than an arbitrary fixed multiple of every admitted power. -/
theorem eventually_bulkApproxFixedPoint_le_rpow {α ϖ high δ κ a : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (hHigh : 0 < high) (hδ : 0 < δ)
    (p : Cutoffs α) (law : EntryLaw α) (ha : 0 < a)
    (hκ₁ : κ < α*(1-2*ϖ)/8) (hκ₂ : κ < 2*removalComparisonExponent p.toRemovalCutoff) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (E η : ℝ), 0 < η → (n : ℝ)^(-ϖ) ≤ η → η ≤ high →
      (coupledUpperPairs law n).real
        (cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ((Real.log n)^(-30/(α-1))))ᶜ ≤ (n : ℝ)^(-10 : ℝ) →
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      let X := bulkDiagonalPowerMean p law i E η 1
      let Y := bulkDiagonalPowerMean p law i E η (α/2)
      δ ≤ ‖z‖ → ‖Y-phi α z Y‖ ≤ a*(n : ℝ)^(-κ) ∧ ‖X-psi α z Y‖ ≤ a*(n : ℝ)^(-κ) := by
  obtain ⟨C,hC,L,hL,hApprox⟩ := eventually_bulkApproxFixedPoint hα hϖ hHigh p law
  let K := C*(1+L*(δ^(-α)+δ^(-1-α/2)))
  have hK : 0 < K := by positivity
  filter_upwards [hApprox,eventually_bulkLogRate_le hα hκ₁ hκ₂ hK ha,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with n hApprox hRate hLog
  intro i E η hη hFloor hTop hBad z X Y hz
  have hApprox := hApprox i E η hη hFloor hTop hBad
  let e := (Real.log n)^(100/(α-1))*(((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-2*removalComparisonExponent p.toRemovalCutoff))
  have he : 0 ≤ e := by
    have h : 0 ≤ Real.log n := zero_le_one.trans hLog
    positivity
  have h₁ := Real.rpow_le_rpow_of_nonpos hδ hz (show -α ≤ 0 by linarith [hα.1])
  have h₂ := Real.rpow_le_rpow_of_nonpos hδ hz (show -1-α/2 ≤ 0 by linarith [hα.1])
  have hL₁ : C*(1+L*‖z‖^(-α)) ≤ K := by
    unfold K
    gcongr
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  have hL₂ : C*(1+L*‖z‖^(-1-α/2)) ≤ K := by
    unfold K
    gcongr
    exact h₂.trans (le_add_of_nonneg_left (by positivity))
  have hR : K*e ≤ a*(n : ℝ)^(-κ) := by
    have h := hRate η hη hFloor
    have hExp : -(2*removalComparisonExponent p.toRemovalCutoff) = -2*removalComparisonExponent p.toRemovalCutoff := by ring
    simpa only [e,mul_assoc,hExp] using h
  exact ⟨hApprox.1.trans ((mul_le_mul_of_nonneg_right hL₁ he).trans hR),
    hApprox.2.trans ((mul_le_mul_of_nonneg_right hL₂ he).trans hR)⟩

end LevyProbe
