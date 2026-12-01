module

public import Gaussian.GOEShiftHeatProfileVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Logarithmic upper and lower variances at the polynomial heat-profile scales. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- Bounded multiplicative changes in the time and radius preserve the
polynomial heat-clock bounds. -/
theorem eventually_goeShiftHeatProfile_power_bounds_of_bounded_clock
    {q α a b r₀ r₁ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop,
      a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ (time n:ℝ) ≤ b*(n:ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ r₀*(n:ℝ)^(64*q+α-1) ≤ r n ∧ r n ≤ r₁*(n:ℝ)^(64*q+α-1)) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ time n ≤ cutoff n ∧ 0 < r n ∧
      r n ≤ r₁*(n:ℝ)^(64*q+α-1) ∧ (time n:ℝ)/r n ≤ (b/r₀)*(n:ℝ)^(-α) := by
  filter_upwards [hScale,eventually_gt_atTop (0:ℕ)] with n hs hn
  obtain ⟨htLo,htHi,htc,hrLo,hrHi⟩ := hs
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hT := (mul_pos ha (Real.rpow_pos_of_pos hN _)).trans_le htLo
  have hR₀ : 0 < r₀*(n:ℝ)^(64*q+α-1) := mul_pos hr₀ (Real.rpow_pos_of_pos hN _)
  have hR := hR₀.trans_le hrLo
  refine ⟨htLo,htc,hR,hrHi,?_⟩
  calc
    _ ≤ (b*(n:ℝ)^(64*q-1))/(r₀*(n:ℝ)^(64*q+α-1)) :=
      div_le_div₀ (hT.trans_le htHi).le htHi hR₀ hrLo
    _ = _ := by
      rw [mul_div_mul_comm,← Real.rpow_sub hN]
      congr 2
      ring

/-- Polynomial separation of the heat and cutoff scales gives the small
positive-time conditions required by the physical test. -/
theorem eventually_goeShiftHeatProfile_geometry_of_power_bounds
    {q α a cR cRatio : ℝ} (hα : 0 < α) (hGap : α < 1-64*q)
    {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ time n ≤ cutoff n ∧ 0 < r n ∧
      r n ≤ cR*(n:ℝ)^(64*q+α-1) ∧ (time n:ℝ)/r n ≤ cRatio*(n:ℝ)^(-α)) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ (time n:ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n:ℝ) ≤ r n ∧ 2*r n < (density:ℝ) := by
  let gap := 1-64*q-α
  have hgap : 0 < gap := by unfold gap; linarith only [hGap]
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hRzero : Tendsto (fun n : ℕ => cR*(n:ℝ)^(-gap)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul cR
      ((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop)
  have hRatioZero : Tendsto (fun n : ℕ => cRatio*(n:ℝ)^(-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul cRatio
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hRadius := hRzero.eventually (Iio_mem_nhds (lt_min zero_lt_one (half_pos hρ₀)))
  filter_upwards [hScale,hRadius,hRatioZero.eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with n hs hRadius hRatio
  obtain ⟨htLo,htc,hr,hrHi,hTR⟩ := hs
  have hRt : (time n:ℝ) ≤ r n := by
    simpa only [one_mul] using (div_le_iff₀ hr).mp (hTR.trans hRatio.le)
  have hR : r n < min (1:ℝ) ((density:ℝ)/2) := by
    rw [show 64*q+α-1 = -gap by unfold gap; ring] at hrHi
    exact hrHi.trans_lt hRadius
  refine ⟨htLo,hRt.trans (hR.le.trans (min_le_left _ _)),htc,hRt,?_⟩
  linarith only [hR.trans_le (min_le_right _ _)]

/-- A polynomial upper bound for the cutoff radius and a polynomial lower
bound for the time give two-sided logarithmic variance once their ratio
vanishes at a positive power. -/
theorem eventually_goeShiftHeatProfileVariance_log_bounds_of_power_bounds
    {q α a cR cRatio : ℝ} (hα : 0 < α) (hSlack : α < 1-64*q)
    (ha : 0 < a) (hcR : 0 < cR) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ time n ≤ cutoff n ∧ 0 < r n ∧
      r n ≤ cR*(n:ℝ)^(64*q+α-1) ∧ (time n:ℝ)/r n ≤ cRatio*(n:ℝ)^(-α)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let V := (goeShiftGaussianVariance (goeShiftHeatProfileTest (time n) density (cutoff n) (r n)) : ℝ)
      c*Real.log (n : ℝ) ≤ V ∧ V ≤ C*Real.log (n : ℝ) := by
  let ρ := (density:ℝ)
  let gap := 1-64*q-α
  let γ := 1-64*q
  let M := ∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x
  let β := 1/(2*Real.pi^2)
  let L := Real.log (ρ/(2*cR))
  let U := |Real.log (2/a)|
  have hρ₀ : 0 < ρ := hρ
  have hgap : 0 < gap := by unfold gap; linarith only [hSlack]
  have hγ : 0 < γ := by unfold γ; linarith only [hSlack,hα]
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨B,hB,hVar⟩ := exists_goeShiftHeatProfileVariance_log_bounds hρ
  let c := β*(1/6:ℝ)^2*(gap/2)
  let C := β*(4*(B+U+γ)+128*M^2)
  refine ⟨c,C,by unfold c; positivity,by unfold C; positivity,?_⟩
  have hRzero : Tendsto (fun n : ℕ => cR*(n:ℝ)^(-gap)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul cR
      ((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop)
  have hTailZero : Tendsto (fun n : ℕ => (2*B*ρ*cRatio)*(n:ℝ)^(-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using Tendsto.const_mul (2*B*ρ*cRatio)
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hLogs : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hScale, eventually_gt_atTop (0:ℕ),
    eventually_goeShiftHeatProfile_geometry_of_power_bounds hα hSlack hρ time cutoff r hScale,
    hRzero.eventually (Iio_mem_nhds (by positivity : 0<ρ/4)),
    hTailZero.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hLogs.eventually (eventually_ge_atTop (1:ℝ)),hLogs.eventually (eventually_ge_atTop (-L/(gap/2)))]
    with n hs hn htSmall hRad hTail hLog hOffset
  intro V
  obtain ⟨htLo,htc,hr,hrHi,hRatio⟩ := hs
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have htBase : 0 < a*N^(64*q-1) := mul_pos ha (Real.rpow_pos_of_pos hN _)
  have ht : 0 < (time n:ℝ) := htBase.trans_le htLo
  have ht' : 0 < time n := ht
  let rMax := cR*N^(-gap)
  have hMax : 0 < rMax := mul_pos hcR (Real.rpow_pos_of_pos hN _)
  have hrMax : r n ≤ rMax := by
    unfold rMax
    rw [show -gap = 64*q+α-1 by unfold gap; ring]
    exact hrHi
  have hRad' : rMax < ρ/4 := hRad
  have hR : 4*r n ≤ ρ := by linarith only [hrMax,hRad']
  let ℓ := r n/ρ
  have hTail' : 2*B*(time n:ℝ)/ℓ ≤ 1/2 := by
    unfold ℓ
    rw [div_div_eq_mul_div,show 2*B*(time n:ℝ)*ρ/r n = (2*B*ρ)*((time n:ℝ)/r n) by ring]
    exact (mul_le_mul_of_nonneg_left hRatio (by positivity)).trans
      (by simpa only [mul_assoc] using hTail.le)
  have hV := hVar (time n) (cutoff n) ht' htc (htSmall.2.1.trans (by norm_num)) (r n) hr hR hTail'
  have hLowLog : L+gap*Real.log N ≤ Real.log (1/(2*ℓ)) := by
    have hDen : 0 < 2*(r n/ρ) := by positivity
    have hUp : 2*(r n/ρ) ≤ 2*(rMax/ρ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrMax hρ₀.le) (by norm_num)
    calc
      _ = Real.log (1/(2*(rMax/ρ))) := by
        have hEq : 1/(2*(rMax/ρ)) = ρ/(2*rMax) := by field_simp
        rw [hEq,Real.log_div hρ₀.ne' (mul_ne_zero (by norm_num) hMax.ne'),
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hMax.ne']
        unfold rMax L
        rw [Real.log_mul hcR.ne' (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN,
          Real.log_div hρ₀.ne' (mul_ne_zero (by norm_num) hcR.ne'),
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hcR.ne']
        ring
      _ ≤ _ := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hDen hUp)
  have hLowLog' : (gap/2)*Real.log N ≤ Real.log (1/(2*ℓ)) := by
    apply le_trans _ hLowLog
    have hOff := (div_le_iff₀ (half_pos hgap)).mp hOffset
    linarith only [hOff]
  have hUpLog : Real.log (2/(time n:ℝ)) ≤ U+γ*Real.log N := calc
    _ ≤ Real.log (2/(a*N^(64*q-1))) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) htBase htLo)
    _ = Real.log (2/a)+γ*Real.log N := by
      rw [Real.log_div (by norm_num) htBase.ne',Real.log_mul ha.ne' (Real.rpow_pos_of_pos hN _).ne',
        Real.log_rpow hN,Real.log_div (by norm_num) ha.ne']
      unfold γ
      ring
    _ ≤ _ := add_le_add (le_abs_self (Real.log (2/a))) le_rfl
  change c*Real.log N ≤ V ∧ V ≤ C*Real.log N
  constructor
  · apply le_trans _ hV.1
    change (β*(1/6:ℝ)^2*(gap/2))*Real.log N ≤ β*((1/6:ℝ)^2*Real.log (1/(2*ℓ)))
    calc
      _ = (β*(1/6:ℝ)^2)*((gap/2)*Real.log N) := by ring
      _ ≤ (β*(1/6:ℝ)^2)*Real.log (1/(2*ℓ)) := mul_le_mul_of_nonneg_left hLowLog' (by positivity)
      _ = _ := by ring
  · refine hV.2.trans ?_
    change β*(4*(B+Real.log (2/(time n:ℝ)))+128*M^2) ≤ C*Real.log N
    unfold C
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    have hP : 0 ≤ 4*(B+U)+128*M^2 := by unfold U; positivity
    linarith only [hUpLog,mul_le_mul_of_nonneg_left hLog hP]

/-- The physical test's exact GOE variance grows logarithmically when the
inner cutoff is widened by a fixed positive power of the dimension. -/
theorem eventually_goeShiftHeatProfileVariance_log_bounds
    {q α κ : ℝ} (hα : 0 < α)
    (hSlack : α < 1-64*q) (hκ : 0 < κ) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ r n = κ*(n : ℝ)^(64*q+α-1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let V := (goeShiftGaussianVariance (goeShiftHeatProfileTest (time n) density (cutoff n) (r n)) : ℝ)
      c*Real.log (n : ℝ) ≤ V ∧ V ≤ C*Real.log (n : ℝ) := by
  have hBounds : ∀ᶠ n : ℕ in atTop,
      1*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ (time n:ℝ) ≤ 1*(n:ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ κ*(n:ℝ)^(64*q+α-1) ≤ r n ∧ r n ≤ κ*(n:ℝ)^(64*q+α-1) := by
    filter_upwards [hScale] with n hs
    obtain ⟨ht,htc,hr⟩ := hs
    simp [ht,htc,hr]
  exact eventually_goeShiftHeatProfileVariance_log_bounds_of_power_bounds hα hSlack
    (show (0:ℝ)<1 by norm_num) hκ hρ time cutoff r
    (eventually_goeShiftHeatProfile_power_bounds_of_bounded_clock (show (0:ℝ)<1 by norm_num) hκ
      time cutoff r hBounds)

end LevyProbe
