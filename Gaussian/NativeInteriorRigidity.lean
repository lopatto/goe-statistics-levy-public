module

public import Gaussian.NativeCDFPowerRate
public import Gaussian.RigidityFromLocalCDF
import Gaussian.GOEConditioning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fixed-time rigidity for particles lying in the centered interior window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- LSY v4 (2.28)–(2.29), with the ascending particle ranks indexed from zero. -/
def freeClassicalLocation {n : ℕ} (u : UpperEntries n) (s : ℝ) (i : Fin n) : ℝ := by
  classical
  exact classicalSpectralLocation (fun E => ∫ b in Iic E, freeDensity u s b)
    (((i : ℝ)+(if Even n then 1 else 1/2))/(n : ℝ))

/-- The fixed-time native law gives microscopic rigidity for every
particle in the centered inner window, with the parity convention and
arbitrary prescribed power and polynomial failure probability. -/
theorem eventually_gaussianFrom_centered_native_interior_rigidity_arbitraryPowerTail
    {δ A ε q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hε : 0 < ε) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u 0 r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {x | ∃ i : Fin n,
        ascendingGOEEigenvalue x i ∈ Icc (-r/4) (r/4) ∧ (n : ℝ)^(ε-1) <
          |ascendingGOEEigenvalue x i-freeClassicalLocation u s i|} ≤ (n : ℝ)^(-q) := by
  classical
  let a := min (ε/2) δ / 2
  let c := (1/A)/Real.pi
  have ha : 0 < a := half_pos (lt_min (half_pos hε) hδ)
  have h2aε : 2*a ≤ ε := by
    have h := min_le_left (ε/2) δ
    unfold a
    linarith only [h,hε]
  have h2aδ : 2*a ≤ δ := by
    have h := min_le_right (ε/2) δ
    unfold a
    linarith only [h]
  have hc : 0 < c := by unfold c; positivity
  have hCDF := eventually_gaussianFrom_centered_native_absolute_cdf_le_rpow hδ hA ha hq
  obtain ⟨C,hC,hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := ((tendsto_rpow_atTop ha).comp hCast).eventually_ge_atTop (4/c)
  have hSize := ((tendsto_rpow_atTop (show 0 < 2*δ by positivity)).comp hCast).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hCDF,hFree,hPow,hSize]
    with n hn hCDF hFree hPow hSize
  intro u r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  let N := (n : ℝ)
  let ρ := N^(2*a-1)
  let e := N^(a-1)
  have hnPos : 0 < n := hn
  letI : Nonempty (Fin n) := ⟨⟨0,hnPos⟩⟩
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hN _
  have he : 0 < e := Real.rpow_pos_of_pos hN _
  have hη₀pos := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη₀pos).trans_le hs₀
  have hρr : ρ ≤ r/4 := by
    apply (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).2
    have hρ' : ρ ≤ N^(δ-1) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right h2aδ _)
    have h4 : (4 : ℝ) ≤ N^(2*δ) := hSize
    have h := mul_le_mul h4 hρ' hρ.le (Real.rpow_nonneg hN.le _)
    exact ((by simpa only [mul_comm ρ] using h : ρ*4 ≤ N^(2*δ)*N^(δ-1)).trans
      (mul_le_mul_of_nonneg_left hη₀ (Real.rpow_nonneg hN.le _))).trans hscale.le
  have hMargin : e < c*ρ/2 := by
    have hp : 4/c ≤ N^a := hPow
    have hTwo : 2 ≤ (c/2)*N^a := by
      refine (show (2 : ℝ)=(c/2)*(4/c) by field_simp [hc.ne']; ring).le.trans
        (mul_le_mul_of_nonneg_left hp (div_nonneg hc.le (by norm_num)))
    have hEq : c*ρ/2 = ((c/2)*N^a)*e := by
      unfold ρ e
      rw [show 2*a-1 = a+(a-1) by ring, Real.rpow_add hN]
      ring
    rw [hEq]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right ((by norm_num : (1 : ℝ) < 2).trans_le hTwo) he
  apply (measureReal_mono _).trans (hCDF u r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag)
  rintro x ⟨i,hi,hBad⟩
  by_contra hNo
  let particle := ascendingGOEEigenvalue x i
  let α := if Even n then (1 : ℝ) else 1/2
  have hα₀ : 0 ≤ α := by unfold α; split <;> norm_num
  have hα₁ : α ≤ 1 := by unfold α; split <;> norm_num
  have hWin : Icc (particle-ρ) (particle+ρ) ⊆ Icc (-r/2) (r/2) := by
    intro E hE
    change -r/4 ≤ particle ∧ particle ≤ r/4 at hi
    exact ⟨by linarith only [hE.1,hi.1,hρr],by linarith only [hE.2,hi.2,hρr]⟩
  have hDensity (E : ℝ) (hE : E ∈ Icc (particle-ρ) (particle+ρ)) :
      c ≤ freeDensity u s E := by
    have h := hFree u 0 r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag E
      (by simpa only [zero_sub,zero_add,neg_div] using hWin hE)
    exact h.1
  have hClose (E : ℝ) (hE : E ∈ Icc (particle-ρ) (particle+ρ)) :
      |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-
        freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ e := by
    rw [freeBranchCDF_eq_integral_Iic_freeDensity hnPos u hs E]
    exact le_of_not_gt fun h => hNo ⟨E,hWin hE,h⟩
  have hRigidity := abs_ascendingGOEEigenvalue_sub_freeLocation_le_of_bulkCDF
    hnPos u x hs i hα₀ hα₁ hρ hMargin hDensity hClose
  have hFun : (fun E : ℝ => freeBranchCDF (eigenvalue u) hs (E : ℂ)) =
      fun E : ℝ => ∫ b in Iic E, freeDensity u s b :=
    funext (freeBranchCDF_eq_integral_Iic_freeDensity hnPos u hs)
  rw [hFun] at hRigidity
  change |particle-freeClassicalLocation u s i| ≤ ρ at hRigidity
  have hRate : ρ ≤ N^(ε-1) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right h2aε _)
  exact (not_lt_of_ge (hRigidity.trans hRate)) hBad

end LevyProbe
