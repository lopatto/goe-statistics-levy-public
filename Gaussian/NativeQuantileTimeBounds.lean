module

public import Gaussian.FiniteNativeMaterialDensity
public import Gaussian.NativeRealBoundaryRegularity
public import Gaussian.NativeFreeDensityBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual finite native rank velocity and material density modulus. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A uniform physical transform bound controls the drift of a fixed rank. -/
theorem abs_freeClassicalLocation_sub_le_of_realStieltjes_bound
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (i : Fin n) {S : Set ℝ}
    {lo hi s t C : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hS : Convex ℝ S)
    (hTimes : ∀ b ∈ S, 0 < b)
    (hWindow : ∀ b ∈ S, freeClassicalLocation u b i ∈ Ioo lo hi)
    (hDensity : ∀ b ∈ S, ∀ E ∈ Ioo lo hi, 0 < freeDensity u b E) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    (∀ b ∈ S, ‖finiteFreeRealStieltjes (eigenvalue u) b (freeClassicalLocation u b i)‖ ≤ C) →
    |freeClassicalLocation u t i-freeClassicalLocation u s i| ≤ C*|t-s| := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro hBound
  let m := fun b => finiteFreeRealStieltjes (eigenvalue u) b (freeClassicalLocation u b i)
  have hDer (b : ℝ) (hb : b ∈ S) :
      HasDerivWithinAt (fun r => freeClassicalLocation u r i) (-(m b).re) S b :=
    hasDerivWithinAt_freeClassicalLocation_time hn u i hb hTimes hWindow hDensity
  have hNorm (b : ℝ) (hb : b ∈ S) : ‖-(m b).re‖ ≤ C := by
    rw [norm_neg,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hBound b hb)
  simpa only [Real.norm_eq_abs] using hS.norm_image_sub_le_of_norm_hasDerivWithin_le hDer hNorm hs ht

/-- A stable rank density changes by its relative variance-time increment. -/
theorem abs_freeDensity_freeClassicalLocation_time_sub_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (i : Fin n) {s t lo hi b D : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hb : 0 < b) (hD : 0 ≤ D)
    (hWindow : ∀ a ∈ Icc s t, freeClassicalLocation u a i ∈ Ioo lo hi)
    (hDensity : ∀ a ∈ Icc s t, ∀ E ∈ Ioo lo hi, 0 < freeDensity u a E)
    (hUpper : ∀ a ∈ Icc s t, freeDensity u a (freeClassicalLocation u a i) ≤ D) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    (∀ a ∈ Icc s t, let w := finiteFreeRealBranch (eigenvalue u) a (freeClassicalLocation u a i)
      b ≤ (1-(a : ℂ)*inversePoleProductAverage (eigenvalue u) w w).re) →
    |freeDensity u t (freeClassicalLocation u t i)-freeDensity u s (freeClassicalLocation u s i)| ≤
      D/(b*s)*(t-s) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro hStable
  let E := fun a => freeClassicalLocation u a i
  let w := fun a => finiteFreeRealBranch (eigenvalue u) a (E a)
  let K := fun a => inversePoleProductAverage (eigenvalue u) (w a) (w a)
  let d := fun a => freeDensity u a (E a)*(K a/(1-(a:ℂ)*K a)).re
  have hTime (a : ℝ) (ha : a ∈ Icc s t) : 0 < a := hs.trans_le ha.1
  have hDer (a : ℝ) (ha : a ∈ Icc s t) :
      HasDerivWithinAt (fun r => freeDensity u r (E r)) (d a) (Icc s t) a := by
    apply hasDerivWithinAt_freeDensity_freeClassicalLocation_time hn u i ha hTime hWindow hDensity
    intro he
    have h := hStable a ha
    change b ≤ (1-(a:ℂ)*K a).re at h
    rw [he,Complex.zero_re] at h
    exact hb.not_ge h
  have hNorm (a : ℝ) (ha : a ∈ Icc s t) : ‖d a‖ ≤ D/(b*s) := by
    rw [Real.norm_eq_abs]
    refine (abs_freeDensity_freeClassicalLocation_timeDerivative_le hn u i (hTime a ha) hb
      (hDensity a ha (E a) (hWindow a ha)) (hStable a ha)).trans ?_
    exact (div_le_div_of_nonneg_right (hUpper a ha) (mul_pos hb (hTime a ha)).le).trans
      (div_le_div_of_nonneg_left hD (mul_pos hb hs) (mul_le_mul_of_nonneg_left ha.1 hb.le))
  have hMVT := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hDer hNorm
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),E] using hMVT

/-- In the original variance-time corridor, the actual central classical
ranks drift at most logarithmically, and their moving densities satisfy the
log-free material bound. -/
theorem exists_eventually_native_quantile_time_bounds {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → RegularAt u E₀ r η₀ 1 A →
      (n : ℝ)^δ*η₀ ≤ s → s ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i : Fin n, |ascendingGOEEigenvalue u i-E₀| ≤ r/4 →
        |freeClassicalLocation u t i-freeClassicalLocation u s i| ≤ C*Real.log n*(t-s) ∧
        |freeDensity u t (freeClassicalLocation u t i)-freeDensity u s (freeClassicalLocation u s i)| ≤
          (A/(Real.pi*b))*((t-s)/s) := by
  intro b
  let d := δ/2
  let H := 1/(16*A^2)
  have hd := half_pos hδ
  have hdδ := half_le_self hδ.le
  have hA₀ := zero_lt_one.trans hA
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨C,hC,hBound⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  have hReal := eventually_finiteNativeRealBoundary_stable hd
    (κ := (1/2 : ℝ)) (by norm_num) (by norm_num) hA
  have hDecay : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-d) < 1/16 :=
    ((tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by norm_num))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),hBound,hReal,hDecay] with n hn hBound hReal hDecay
  intro u E₀ r η₀ s t hr hr₁ hEta hReg hS₀ hst hT₁ hDiag i hi
  have hn₀ : 0 < n := (by norm_num : 0 < (2 : ℕ)).trans_le hn
  let _ : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  let N := (n : ℝ)
  have hN : 1 < N := by
    change 1 < (n : ℝ)
    exact Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < (2 : ℕ)) hn)
  have hN₀ := zero_lt_one.trans hN
  have hη : 0 < η₀ := (Real.rpow_pos_of_pos hN₀ _).trans_le hEta
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN₀ _) hη).trans_le hS₀
  have hEta' : N^(d-1) ≤ η₀ :=
    (Real.rpow_le_rpow_of_exponent_le hN.le (sub_le_sub_right hdδ 1)).trans hEta
  have hS₀' : N^d*η₀ ≤ s :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN.le hdδ) hη.le).trans hS₀
  have hrSq : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hT₁' : t ≤ N^(-d)*r := hT₁.trans
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg hdδ))
      hrSq (sq_nonneg _) (Real.rpow_nonneg hN₀.le _))
  have hScale : N^(2*d)*η₀ < r := by
    rw [show 2*d = δ by unfold d; ring]
    exact ((hS₀.trans hst).trans hT₁).trans_lt ((mul_lt_mul_of_pos_right
      (Real.rpow_lt_one_of_one_lt_of_neg hN (neg_neg_of_pos hδ)) (sq_pos_of_pos hr)).trans_le
      (by simpa only [one_mul] using hrSq))
  have hTime (a : ℝ) (ha : a ∈ Icc s t) : 0 < a := hs.trans_le ha.1
  have hWindow (a : ℝ) (ha : a ∈ Icc s t) :
      freeClassicalLocation u a i ∈ Ioo (E₀-r/2) (E₀+r/2) := by
    have hQ := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn₀ u (hTime a ha) i
    have hSqrt := Real.sqrt_le_sqrt (ha.2.trans hT₁)
    rw [Real.sqrt_mul (Real.rpow_nonneg hN₀.le _),Real.sqrt_sq hr.le] at hSqrt
    have hSquare : Real.sqrt (N^(-δ)) = N^(-d) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le]
      congr 1
      unfold d
      ring
    rw [hSquare] at hSqrt
    have hSmall := mul_lt_mul_of_pos_right hDecay hr
    have hDist := abs_sub_le (freeClassicalLocation u a i) (ascendingGOEEigenvalue u i) E₀
    have hClose : |freeClassicalLocation u a i-E₀| < r/2 := by
      linarith only [hQ,hSqrt,hSmall,hDist,hi,hr]
    exact ⟨by linarith only [(abs_lt.mp hClose).1],by linarith only [(abs_lt.mp hClose).2]⟩
  have hR (a : ℝ) (ha : a ∈ Icc s t) (E : ℝ) (hE : E ∈ Icc (E₀-r/2) (E₀+r/2)) :=
    hBound u E₀ r η₀ a hr hr₁ hEta' hScale hReg (hS₀'.trans ha.1) (ha.2.trans hT₁') hDiag E hE
  have hDensity (a : ℝ) (ha : a ∈ Icc s t) (E : ℝ) (hE : E ∈ Ioo (E₀-r/2) (E₀+r/2)) :
      0 < freeDensity u a E := (by positivity : 0 < (1/A)/Real.pi).trans_le
    (hR a ha E ⟨hE.1.le,hE.2.le⟩).1
  have hNorm (a : ℝ) (ha : a ∈ Icc s t) :
      ‖finiteFreeRealStieltjes (eigenvalue u) a (freeClassicalLocation u a i)‖ ≤ C*Real.log n := by
    have hW := hWindow a ha
    exact norm_finiteFreeRealStieltjes_le_of_positiveHeight hn₀ u (hTime a ha) hH _
      (hR a ha _ ⟨hW.1.le,hW.2.le⟩).2.2
  refine ⟨?_,?_⟩
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      abs_freeClassicalLocation_sub_le_of_realStieltjes_bound hn₀ u i
        (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) (convex_Icc s t) hTime
        hWindow hDensity hNorm
  · have hUpper (a : ℝ) (ha : a ∈ Icc s t) :
        freeDensity u a (freeClassicalLocation u a i) ≤ A/Real.pi :=
      (hR a ha _ ⟨(hWindow a ha).1.le,(hWindow a ha).2.le⟩).2.1
    have hS (a : ℝ) (ha : a ∈ Icc s t) :
        let w := finiteFreeRealBranch (eigenvalue u) a (freeClassicalLocation u a i)
        b ≤ (1-(a : ℂ)*inversePoleProductAverage (eigenvalue u) w w).re := by
      have hW := hWindow a ha
      have hE : freeClassicalLocation u a i ∈ Icc (E₀-(1-1/2)*r) (E₀+(1-1/2)*r) := by
        simpa only [show (1-1/2 : ℝ)*r=r/2 by ring] using
          (show freeClassicalLocation u a i ∈ Icc (E₀-r/2) (E₀+r/2) from ⟨hW.1.le,hW.2.le⟩)
      exact ((hReal hn₀ u E₀ r η₀ a hr hr₁ hEta' hScale hReg
        (hS₀'.trans ha.1) (ha.2.trans hT₁') hDiag).2 _ hE).2.2.2
    exact (abs_freeDensity_freeClassicalLocation_time_sub_le hn₀ u i hs hst hb (by positivity)
      hWindow hDensity hUpper hS).trans_eq (by ring)

end LevyProbe
