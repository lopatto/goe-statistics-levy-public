module

public import Gaussian.DeformedShiftNearAxis
public import Gaussian.DeformedShiftPhysicalPrimitive
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The near-axis error for the actual growing heat primitive and the
common native retained-area threshold. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- The two signed near-axis contributions have respective rates
`N^(10δ-ω)` and `N^(5δ-P)` for the actual heat test. -/
theorem exists_eventually_deformedShift_actualNearAxisPower
    {δ ω₁ A P : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (hω₁ : 10*δ < ω₁) (hP : 5*δ < P)
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ε := N^(5*δ-1)
      let R := N^P
      ∀ (u : UpperEntries n) (r₀ η₀ t : ℝ), 0 < r₀ → r₀ ≤ 1 →
        N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ →
        RegularAt u 0 r₀ η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r₀^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        2*N^(4*δ-1) ≤ ε → ε ≤ 1/(32*A^2) → ε < R → 1 ≤ (density:ℝ)*R →
        ∀ (q cutoff : ℝ≥0) (r : ℝ), 0 < q → q ≤ 1 → q ≤ cutoff →
          (q:ℝ) ≤ r → N^(ω₁-1) ≤ (q:ℝ) → 2*r < (density:ℝ)*(r₀/4) →
          ∀ s : ℝ,
            let f := deformedShiftGrowingRawHeatProfileTest q density cutoff r R
            let χ := scaledShiftCutoff R
            let μ := gaussianFrom u t
            let W := shiftSpectralPhase μ f s
            ‖∫ p in {p : ℝ × ℝ | |p.2| ≤ ε},
              helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2‖ ≤ C*N^(-c) := by
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  let c := min (ω₁-10*δ) (P-5*δ)
  have hc : 0 < c := lt_min (sub_pos.mpr hω₁) (sub_pos.mpr hP)
  refine ⟨4*B*(A+5),by positivity,c,hc,?_⟩
  filter_upwards [eventually_norm_integral_deformedShift_covariance_nearAxis_le hδ hδ₄ hA,
    eventually_gt_atTop (0:ℕ)] with n hNear hn
  intro N ε R u r₀ η₀ t hr₀ hr₁ hη₀ hWin hReg htLo htHi hDiag hεLo hεh hεR hρR q cutoff r hq hq₁ hqCut hqr hqLo hInner s f χ μ W
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hε : 0 < ε := Real.rpow_pos_of_pos hN _
  have hq' : 0 < (q:ℝ) := hq
  obtain ⟨hf,hfS,_,_,_,_,hL,_,_,hFar⟩ := hTest q cutoff r R hq hq₁ hqCut hqr hR hρR
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf₁ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf₂)).2.2
  have hfI : Integrable (fun x => |deriv (deriv f) x|) :=
    hf₁.continuous_deriv_one.abs.integrable_of_hasCompactSupport hfS.deriv.deriv.abs
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by norm_num)
  have hχS : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hflat (y : ℝ) (hy : y ∈ Ioo (-R) R) : χ y = 1 :=
    scaledShiftCutoff_eq_one hR ((abs_lt.2 hy).le)
  let C₀ : Set ℝ := Icc (-(r₀/4)) (r₀/4)
  have hFar' : (∫ x in C₀ᶜ, |deriv (deriv f) x|) ≤ B/R := by
    refine hFar C₀ᶜ measurableSet_Icc.compl ?_
    intro x hx
    have hx' : ¬ |x| ≤ r₀/4 := fun h => hx (abs_le.1 h)
    exact hInner.trans_le (mul_le_mul_of_nonneg_left (not_le.mp hx').le (by positivity))
  have hεh' : ε ≤ (1/(16*A^2))/2 := hεh.trans_eq (by ring)
  have hActual := hNear u 0 r₀ η₀ t hr₀ hr₁ hη₀ hWin hReg htLo htHi hDiag
    hf₂ hχ hfS hχS hfI hR hflat (even_scaledShiftCutoff R) s ε hεLo hεh' hεR
  simp only [zero_sub,zero_add] at hActual
  have hFirst : N*ε^2/(q:ℝ) ≤ N^(-c) := by
    calc
      _ ≤ N*ε^2/N^(ω₁-1) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hqLo
      _ = N^(10*δ-ω₁) := by
        dsimp only [ε]
        rw [← Real.rpow_mul_natCast hN.le]
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_add hN,← Real.rpow_sub hN]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by
        have h := min_le_left (ω₁-10*δ) (P-5*δ)
        change c ≤ _ at h
        linarith only [h])
  have hSecond : N*ε/R ≤ N^(-c) := by
    calc
      _ = N^(5*δ-P) := by
        dsimp only [ε,R]
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_add hN,← Real.rpow_sub hN]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by
        have h := min_le_right (ω₁-10*δ) (P-5*δ)
        change c ≤ _ at h
        linarith only [h])
  calc
    _ ≤ 4*N*ε^2*(A+4)*(B/(q:ℝ))+4*N*ε*(B/R) := by
      refine hActual.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left hL (by positivity)
      · exact mul_le_mul_of_nonneg_left hFar' (by positivity)
    _ = (4*B*(A+4))*(N*ε^2/(q:ℝ))+(4*B)*(N*ε/R) := by ring
    _ ≤ 4*B*(A+5)*N^(-c) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hFirst (by positivity : 0 ≤ 4*B*(A+4)))
        (mul_le_mul_of_nonneg_left hSecond (by positivity : 0 ≤ 4*B))
      convert h using 1 <;> ring

end LevyProbe
