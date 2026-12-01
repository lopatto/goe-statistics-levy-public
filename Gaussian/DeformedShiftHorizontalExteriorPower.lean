module

public import Gaussian.ShiftHelfferHorizontalExterior
public import Gaussian.DeformedShiftPhysicalPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growing physical cutoff makes the exterior horizontal contribution negligible. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

private theorem exists_horizontalExteriorLogPower {p B : ℝ} (hp : 5 < p) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      let R := N^p
      (B/R)*(2*(2*N*Real.sqrt R+2*Real.sqrt 2*N^5*Real.log (2*R/Real.sqrt R))) ≤ C*N^(-c) := by
  let e := (p-5)/2
  let c := min (p/2-1) e
  let L := Real.log 2+(p/2)/e
  have he : 0 < e := by dsimp only [e]; linarith only [hp]
  have hc : 0 < c := lt_min (by linarith only [hp]) he
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨c,4*B+4*B*Real.sqrt 2*L,hc,by positivity,?_⟩
  intro N hN₁ R
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hSQ : Real.sqrt R = N^(p/2) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [R]
    rw [← Real.rpow_mul hN.le]
    congr 1
    ring
  have hLog : Real.log (2*R/Real.sqrt R) = Real.log 2+(p/2)*Real.log N := by
    rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hR).ne',Real.log_mul (by norm_num) hR.ne',
      hSQ]
    simp only [R,Real.log_rpow hN]
    ring
  have hLogMax : Real.log (2*R/Real.sqrt R) ≤ L*N^e := by
    rw [hLog]
    have hNpow : 1 ≤ N^e := Real.one_le_rpow hN₁ he.le
    have hA := mul_le_mul_of_nonneg_left hNpow (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have hB := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hN.le he)
      (by linarith only [hp] : 0 ≤ p/2)
    dsimp only [L]
    convert add_le_add hA hB using 1 <;> ring
  have hFirst : N*Real.sqrt R/R = N^(-(p/2-1)) := by
    rw [hSQ]
    change N*N^(p/2)/N^p = _
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,← Real.rpow_sub hN]
    congr 1
    ring
  have hSecond : N^5/R = N^(5-p) := by
    change N^(5:ℕ)/N^p = _
    rw [← Real.rpow_natCast,← Real.rpow_sub hN]
    norm_num
  have hFirstMon : N^(-(p/2-1)) ≤ N^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_left _ _))
  have hSecondMon : N^(5-p)*N^e ≤ N^(-c) := by
    rw [← Real.rpow_add hN,show 5-p+e = -e by dsimp only [e]; ring]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_right _ _))
  calc
    _ = 4*B*(N*Real.sqrt R/R)+4*B*Real.sqrt 2*(N^5/R)*Real.log (2*R/Real.sqrt R) := by ring
    _ = 4*B*N^(-(p/2-1))+4*B*Real.sqrt 2*N^(5-p)*Real.log (2*R/Real.sqrt R) := by rw [hFirst,hSecond]
    _ ≤ 4*B*N^(-c)+4*B*Real.sqrt 2*N^(5-p)*(L*N^e) :=
      add_le_add (mul_le_mul_of_nonneg_left hFirstMon (by positivity))
        (mul_le_mul_of_nonneg_left hLogMax (by positivity))
    _ = 4*B*N^(-c)+(4*B*Real.sqrt 2*L)*(N^(5-p)*N^e) := by ring
    _ ≤ 4*B*N^(-c)+(4*B*Real.sqrt 2*L)*N^(-c) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hSecondMon (by positivity))
    _ = _ := by ring

/-- The actual cutoff primitive has an exterior horizontal error with a
positive power, uniformly in its shrinking interior cutoff and in the
kernel as long as the two original covariance envelopes hold. -/
theorem exists_deformedShift_horizontalExteriorPower
    {p : ℝ} (hp : 5 < p) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      let N := (n:ℝ)
      let R := N^p
      ∀ {q cutoff : ℝ≥0} {r bulk ℓ : ℝ},
      0 < q → q ≤ 1 → q ≤ cutoff → (q:ℝ) ≤ r → 1 ≤ (ρ:ℝ)*R →
      0 < ℓ → 2*r < (ρ:ℝ)*bulk/4 →
      ∀ K : ℂ → ℂ, Measurable K →
      (∀ x y : ℝ, y ≠ 0 → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ (2*N)/|y|) →
      (∀ x y : ℝ, Real.sqrt R ≤ |y| →
        ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ (2*Real.sqrt 2*N^5)/|y|^2) →
      let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
      let E := {x : ℝ | bulk/4 ≤ |x|} ×ˢ {y : ℝ | ℓ ≤ |y|}
      let F (xy : ℝ × ℝ) := Complex.I*(xy.2:ℂ)*Complex.ofReal (deriv (deriv f) xy.1)*
        (scaledShiftCutoff R xy.2:ℂ)*K ((xy.1:ℂ)+(xy.2:ℂ)*Complex.I)
      IntegrableOn F E ∧ ‖∫ xy in E, F xy‖ ≤ C*N^(-c) := by
  obtain ⟨B,hB,hProfile⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  obtain ⟨c,C,hc,hC,hPower⟩ := exists_horizontalExteriorLogPower hp hB.le
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn N R q cutoff r bulk ℓ hq hq₁ hqc hqr hSize hℓ hNear K hK hLow hHigh f E F
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hR₁ : 1 ≤ R := Real.one_le_rpow hN₁ (by linarith only [hp])
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let S := {x : ℝ | bulk/4 ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hRho : 0 < (ρ:ℝ) := hρ
  obtain ⟨hf,hFc,_,_,_,_,_,_,_,hL1⟩ := hProfile q cutoff r R hq hq₁ hqc hqr hR hSize
  have hNorm : (∫ x in S, |deriv (deriv f) x|) ≤ B/R :=
    hL1 S hS (fun x hx => hNear.trans_le (by
      have hScl := mul_le_mul_of_nonneg_left hx hRho.le
      convert hScl using 1
      ring))
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hInt : Integrable (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf₂)).2.2.continuous_deriv_one).integrable_of_hasCompactSupport hFc.deriv.deriv
  obtain ⟨hF,hBound⟩ := norm_integral_horizontalExterior_le hR₁ hℓ
    (show 0 ≤ 2*N by dsimp only [N]; positivity)
    (show 0 ≤ 2*Real.sqrt 2*N^5 by dsimp only [N]; positivity)
    hf₂ hInt hS K hK hLow hHigh
  refine ⟨hF,hBound.trans ((mul_le_mul_of_nonneg_right hNorm ?_).trans (hPower N hN₁))⟩
  have hSqrtR : Real.sqrt R ≤ R := (Real.sqrt_le_left hR.le).2 (by
    nlinarith only [hR₁,mul_nonneg hR.le (sub_nonneg.mpr hR₁)])
  have hLog : 0 ≤ Real.log (2*R/Real.sqrt R) :=
    Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr hR)).2 (hSqrtR.trans (by linarith only [hR])))
  positivity

end LevyProbe
