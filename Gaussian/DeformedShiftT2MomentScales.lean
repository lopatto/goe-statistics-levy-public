module

public import Gaussian.DeformedShiftT1NativeCubic
public import Gaussian.DeformedShiftResponseHigherScale

/-! A single fixed constant suffices for each of the finite lists of
Schur moments used in the actual T2 Cauchy–Schwarz estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem exists_fixed_moment_power_majorant (m : ℕ) (C : ℕ → ℝ)
    (hC : ∀ k, 0 ≤ C k) : ∃ A ≥ 1, ∀ k : ℕ, 0 < k → k ≤ m → C k ≤ A^k := by
  let S := Finset.Icc (1:ℕ) m
  let A := 1+∑ k ∈ S, C k
  have hS : 0 ≤ ∑ k ∈ S, C k := Finset.sum_nonneg fun k _ => hC k
  have hA : 1 ≤ A := le_add_of_nonneg_right hS
  refine ⟨A,hA,?_⟩
  intro k hk hm
  have hkS : k ∈ S := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hk,hm⟩
  have h₁ : C k ≤ ∑ j ∈ S, C j := Finset.single_le_sum (fun j _ => hC j) hkS
  exact (h₁.trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ hA hk.ne')

/-- Simultaneous actual Schur moment bounds on a clipped native disk.
The scales retain the physical diagonal Gaussian and the Ward response. -/
theorem exists_deformedShift_T2_native_moment_scales {M : ℝ} (hM : 0 ≤ M) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
      (i : Fin n) {t : ℝ}, 0 < t → ∀ {z : ℂ}, z.im ≠ 0 →
      ∀ {K R : ℝ}, 0 ≤ K → |z.im| ≤ 1 → 1 ≤ (n : ℝ)*|z.im| → K ≤ (n : ℝ)*|z.im| →
      0 < R → R ≤ |z.im|/2 → (2*K/((n : ℝ)*|z.im| * R))^2 ≤ 4/((n : ℝ)*|z.im|^3) →
      |(deformedFreeStieltjesComplex u t z).im| ≤ M →
      ∀ {G : Set (UpperEntries n)}, MeasurableSet G →
      (∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z R),
        ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
          K/((n : ℝ)*|v.im|)) →
      let μ := gaussianFrom u t
      let a := |z.im|
      let D (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
      let Q (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
      let F := deformedShiftSchurScale (n : ℝ) t a
      let H := (t/(n : ℝ))*Real.sqrt ((n : ℝ)/a^3)
      μ.real Gᶜ ≤ (a/(n : ℝ))^16 →
      (∀ k : ℕ, 0 < k → k ≤ 16 →
        (∫ w, ‖D w-(∫ v, D v ∂μ)‖^k ∂μ) ≤ (A*(K+1)*F)^k) ∧
      (∀ k : ℕ, 0 < k → k ≤ 8 →
        (∫ w, ‖Q w-(∫ v, Q v ∂μ)‖^k ∂μ) ≤ (B*(K+3)*H)^k) := by
  obtain ⟨A,hA,hAM⟩ := exists_fixed_moment_power_majorant 16 (deformedShiftSchurMomentConstant M)
    (fun k => (deformedShiftSchurMomentConstant_pos hM k).le)
  obtain ⟨B,hB,hBM⟩ := exists_fixed_moment_power_majorant 8 (deformedShiftResponseMomentConstant M)
    (fun k => by unfold deformedShiftResponseMomentConstant; positivity)
  refine ⟨A,B,hA,hB,?_⟩
  intro n u hu i t ht z hz K R hK ha₁ hNa hSize hR hRη hCavity hFree G hG hLocal μ a D Q F H hp
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have ha : 0 < a := abs_pos.mpr hz
  have hp₀ : 0 ≤ a/(n : ℝ) := by positivity
  have hp₁ : a/(n : ℝ) ≤ 1 := (div_le_one hN).2 (ha₁.trans hN₁)
  have hpK (k : ℕ) (hk : k ≤ 16) : μ.real Gᶜ ≤ (a/(n : ℝ))^k := hp.trans
    (pow_le_pow_of_le_one hp₀ hp₁ hk)
  have hpOne : μ.real Gᶜ ≤ a/(n : ℝ) := by simpa only [pow_one] using hpK 1 (by decide)
  refine ⟨?_,?_⟩
  · intro k hk hm
    have h := integral_norm_pow_centered_deformedShiftSchurDenominator_le_native u hu i ht.le hz
      hk hM hK ha₁ hNa hSize hFree hG (fun w hw => hLocal w hw z (mem_insert _ _)) hpOne (hpK k hm)
    have hCoeff := (deformedShiftSchur_momentCoefficient_le hM hK k).2
    have hCoeff' : deformedShiftSchurMomentConstant M k*(K+1)^k ≤ A^k*(K+1)^k :=
      mul_le_mul_of_nonneg_right (hAM k hk hm) (by positivity)
    refine h.trans ((mul_le_mul_of_nonneg_right (hCoeff.trans hCoeff')
      (by unfold deformedShiftSchurScale; positivity)).trans_eq ?_)
    simp only [F,mul_pow]
    ring
  · intro k hk hm
    have h := integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_nativeRadius u hu i ht hz
      hk hM hK ha₁ hNa hSize hR hRη hCavity hG hFree hLocal (hpK k (hm.trans (by decide)))
    refine h.trans ((mul_le_mul_of_nonneg_right (hBM k hk hm) (by positivity)).trans_eq ?_)
    simp only [H,mul_pow]
    ring

end LevyProbe
