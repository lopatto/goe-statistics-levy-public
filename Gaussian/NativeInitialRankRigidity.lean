module

public import Gaussian.NativeBulkCDFCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fixed-time bulk rigidity for the deterministic initial ranks of LSY v4 (2.31). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The LSY free quantile associated to an initial bulk label lies in any
slightly larger bulk window at the permitted variance times. -/
theorem eventually_freeClassicalLocation_mem_bulk_of_initial
    {δ q q' : ℝ} (hδ : 0 < δ) (hq : q < q') :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) {r s : ℝ}, 0 < r → 0 < s →
      s ≤ Real.rpow n (-δ)*r^2 → ∀ i : Fin n,
      ascendingGOEEigenvalue u i ∈ Icc (-(q*r)) (q*r) →
      freeClassicalLocation u s i ∈ Icc (-(q'*r)) (q'*r) := by
  let σ := q'-q
  have hσ : 0 < σ := sub_pos.mpr hq
  have hDecay : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-(δ/2)) < σ/2 :=
    ((tendsto_rpow_neg_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (half_pos hσ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hDecay] with n hn hDecay
  intro u r s hr hs hs' i hi
  have hnPos : 0 < n := hn
  have hSmall : 2*Real.sqrt s ≤ σ*r := by
    have h : Real.sqrt s ≤ Real.sqrt (((n : ℝ)^(-δ))*r^2) := Real.sqrt_le_sqrt hs'
    rw [Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.sqrt_sq hr.le] at h
    have hExp : Real.sqrt ((n : ℝ)^(-δ)) = (n : ℝ)^(-(δ/2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    rw [hExp] at h
    linarith only [h,mul_le_mul_of_nonneg_right hDecay.le hr.le]
  have hDist := abs_le.mp (abs_freeClassicalLocation_sub_initial_le_two_sqrt hnPos u hs i)
  have hSum : q*r+σ*r = q'*r := by dsimp [σ]; ring
  exact ⟨by linarith only [hi.1,hDist.1,hSmall,hSum],
    by linarith only [hi.2,hDist.2,hSmall,hSum]⟩

/-- LSY v4 Theorem 2.7 (2.31) at a deterministic permissible variance time.
All ranks whose initial eigenvalues lie in the fixed interior fraction are
controlled on the same event. -/
theorem eventually_gaussianFrom_initial_bulk_rigidity_arbitraryPowerTail
    {δ A q ε D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q) (hq' : q < 1)
    (hε : 0 < ε) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ → RegularAt u 0 r η₀ 10 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {x | ∃ i : Fin n,
        ascendingGOEEigenvalue u i ∈ Icc (-(q*r)) (q*r) ∧ (n : ℝ)^(ε-1) ≤
          |ascendingGOEEigenvalue x i-freeClassicalLocation u s i|} ≤ (n : ℝ)^(-D) := by
  classical
  let q' := (q+1)/2
  let σ := (q'-q)/2
  let c := (1/A)/Real.pi
  let a := min ε δ / 3
  have hqLt : q < q' := by dsimp [q']; linarith only [hq']
  have hq'₀ : 0 < q' := hq.trans hqLt
  have hq'₁ : q' < 1 := by dsimp [q']; linarith only [hq']
  have hσ : 0 < σ := half_pos (sub_pos.mpr hqLt)
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := div_pos (lt_min hε hδ) (by norm_num)
  have hεa : 2*a < ε := by
    have h := min_le_left ε δ
    dsimp [a]
    linarith only [h,hε]
  have hδa : 2*a ≤ δ := by
    have h := min_le_right ε δ
    dsimp [a]
    linarith only [h,hδ]
  have hInput := eventually_gaussianFrom_bulk_absolute_cdf_and_density
    hδ hA ha hq'₀ hq'₁ hD
  have hQuantile := eventually_freeClassicalLocation_mem_bulk_of_initial hδ
    (show q < q+σ by linarith only [hσ])
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hMargin := ((tendsto_rpow_atTop ha).comp hCast).eventually_ge_atTop (2/c)
  have hSmall := ((tendsto_rpow_neg_atTop hδ).comp hCast).eventually (Iio_mem_nhds hσ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),hInput,hQuantile,hMargin,hSmall]
    with n hn hInput hQuantile hMargin hSmall
  intro u r η₀ s hr hr₁ hη₀ hreg hs₀ hs₁ hDiag
  let N := (n : ℝ)
  let ρ := N^(2*a-1)
  let e := N^(a-1)
  have hnPos : 0 < n := (by norm_num : 0 < (2 : ℕ)).trans_le hn
  letI : Nonempty (Fin n) := ⟨⟨0,hnPos⟩⟩
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  have hN₁ : 1 < N := by
    change (1 : ℝ) < (n : ℝ)
    exact Nat.one_lt_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hN _
  have he : 0 < e := Real.rpow_pos_of_pos hN _
  have hη₀pos := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη₀pos).trans_le hs₀
  have hρr : ρ ≤ σ*r := by
    have hρ' : ρ ≤ η₀ :=
      (Real.rpow_le_rpow_of_exponent_le hN₁.le (sub_le_sub_right hδa _)).trans hη₀
    have hηs : η₀ ≤ s :=
      (le_mul_of_one_le_left hη₀pos.le (Real.one_le_rpow hN₁.le hδ.le)).trans hs₀
    have hSq : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right hr.le hr₁]
    exact ((hρ'.trans hηs).trans hs₁).trans
      ((mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hN.le _)).trans
        (mul_le_mul_of_nonneg_right (mem_Iio.mp hSmall).le hr.le))
  have hGap : e < c*ρ := by
    have hTwo : 2 ≤ c*N^a := by
      refine (show (2 : ℝ)=c*(2/c) by field_simp [hc.ne']).le.trans
        (mul_le_mul_of_nonneg_left hMargin hc.le)
    have hEq : c*ρ = (c*N^a)*e := by
      unfold ρ e
      rw [show 2*a-1 = a+(a-1) by ring, Real.rpow_add hN,mul_assoc]
    rw [hEq]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right ((by norm_num : (1 : ℝ) < 2).trans_le hTwo) he
  obtain ⟨hDensity,hCDF⟩ := hInput u r η₀ s hr hr₁ hη₀ hreg hs₀ hs₁ hDiag
  refine (measureReal_mono ?_).trans hCDF
  rintro x ⟨i,hi,hBad⟩
  by_contra hNo
  let γ := freeClassicalLocation u s i
  have hγ : γ ∈ Icc (-((q+σ)*r)) ((q+σ)*r) := hQuantile u hr hs hs₁ i hi
  have hSum : (q+σ)*r+σ*r=q'*r := by dsimp [σ]; ring
  have hWin : Icc (γ-ρ) (γ+ρ) ⊆ Icc (-(q'*r)) (q'*r) := by
    intro E hE
    exact ⟨by linarith only [hE.1,hγ.1,hρr,hSum],by linarith only [hE.2,hγ.2,hρr,hSum]⟩
  have hClose (E : ℝ) (hE : E ∈ Icc (γ-ρ) (γ+ρ)) :
      |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-
        freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ e := by
    rw [freeBranchCDF_eq_integral_Iic_freeDensity hnPos u hs]
    exact le_of_not_gt fun h => hNo ⟨E,hWin hE,h⟩
  have hRig := abs_ascendingGOEEigenvalue_sub_freeClassicalLocation_le_of_CDF hnPos u x hs i
    hρ hGap (fun E hE => hDensity E (hWin hE)) hClose
  have hRate : ρ < N^(ε-1) :=
    Real.rpow_lt_rpow_of_exponent_lt hN₁ (sub_lt_sub_right hεa _)
  exact (not_le_of_gt (hRig.trans_lt hRate)) hBad

end LevyProbe
