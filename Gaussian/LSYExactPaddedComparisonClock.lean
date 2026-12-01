module

public import Gaussian.LSYMatchedDensityContinuity
public import Gaussian.MatchedVarianceClockSplit
public import Gaussian.DysonPaddedDilation
public import Gaussian.LSYCenterRank

/-! The actual matched and padded clock hits the nominal comparison time. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- Under the original variance corridor, choose the earlier deterministic
smoothing time so that the density-normalized, enlarged Dyson clock is
exactly the nominal comparison time. The same selected rank is retained
at the original fixed endpoint. -/
theorem exists_eventually_lsy_exact_padded_comparison_clock
    {δ A ω₁ : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hω₁ : 0 < ω₁)
    (hω₁₁ : ω₁ < 1) (hGap : ω₁ < 2*δ) :
    ∃ Q > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t → t ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ i₀ : Fin (n+1), ∃ t₀ : ℝ,
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let b := freeClassicalLocation u t₀ i₀
        let a := freeDensity u t₀ b/semicircleDensity 0
        let h := t-t₀
        |freeClassicalLocation u t i₀| ≤ Q/N ∧ |b| ≤ G/8 ∧
        0 < t₀ ∧ t₀ < t ∧ t/2 ≤ t₀ ∧
        N^(δ/2)*g ≤ t₀ ∧ t₀ ≤ N^(-δ/2)*G^2 ∧ (1/2:ℝ)*N^(2*δ-1) ≤ t₀ ∧
        a ∈ Icc (1/A) A ∧
        h ∈ Icc (N^(ω₁-1)/(2*A^2)) ((2*A^2)*N^(ω₁-1)) ∧
        κ*a^2*h = M^(ω₁-1) ∧ 0 < freeDensity u t 0 := by
  let K := 2*A^2
  have hA₀ := zero_lt_one.trans hA
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨Q,hQ,hRank⟩ := exists_eventually_lsy_center_rank hδ hA hω₁ hGap
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨Q,hQ,?_⟩
  filter_upwards [hSucc.eventually hRank,
    hSucc.eventually (eventually_lsy_variance_prefactor_corridor hδ hω₁ hGap hK.le),
    eventually_lsy_matched_density_continuousOn (Q:=Q) hδ hA hω₁ hGap hK.le] with n hRank hCorr hContinuous
  intro u G g t hG hG₁ hg hReg htLo htHi hDiag
  obtain ⟨i₀,hNearest,_,_,_,hDensity⟩ := hRank u G g t hG hG₁ hg hReg htLo htHi hDiag
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  let a (s : ℝ) := freeDensity u s (freeClassicalLocation u s i₀)/semicircleDensity 0
  let w := K*N^(ω₁-1)
  let target := M^(ω₁-1)
  have hN : 0 < N := by unfold N; positivity
  have hM : 0 < M := by unfold M; positivity
  have hPower := Real.rpow_pos_of_pos hN (ω₁-1)
  have hTarget : 0 < target := Real.rpow_pos_of_pos hM _
  have hW : 0 ≤ w := mul_nonneg hK.le hPower.le
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos _
  obtain ⟨hκL,hκU⟩ := dysonPaddedEnergyScale_bounds n
  have hN_M : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hM₂ : M ≤ 2*N := by unfold N M; push_cast; linarith only
  have hTargetN : target ≤ N^(ω₁-1) := Real.rpow_le_rpow_of_nonpos hN hN_M (by linarith only [hω₁₁])
  have hNeed : target ≤ κ*(1/A)^2*w := by
    have hEq : κ*(1/A)^2*w = (2*κ)*N^(ω₁-1) := by unfold w K; field_simp [hA₀.ne'] <;> ring
    rw [hEq]
    exact hTargetN.trans (by
      have h : 1 ≤ 2*κ := by change (1/2:ℝ) ≤ κ at hκL; linarith only [hκL]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h hPower.le)
  obtain ⟨hCA,hBounds⟩ := hContinuous u G g t hG hG₁ hg hReg htLo htHi hDiag i₀ hNearest
  obtain ⟨s,hs,hsLt,hClock,hsLower,_⟩ :=
    exists_matched_varianceClock_split hW hκ (by positivity : 0 < 1/A) hTarget hCA
      (fun s hs => (hBounds s hs).2) hNeed
  obtain ⟨_,_,_,_,_,hTimes⟩ := hCorr g G t hG hG₁ hg htLo htHi
  obtain ⟨hsPos,hsHalf,hsLo,hsHi,hsPow⟩ := hTimes s hs
  have hElapsedUpper : t-s ≤ w := by linarith only [hs.1]
  have hTargetLower : N^(ω₁-1)/2 ≤ target := by
    have h := Real.rpow_le_rpow_of_nonpos hM hM₂ (by linarith only [hω₁₁] : ω₁-1 ≤ 0)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hN.le] at h
    have hTwo : (2:ℝ)⁻¹ ≤ (2:ℝ)^(ω₁-1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hω₁])
    exact (show N^(ω₁-1)/2 ≤ (2:ℝ)^(ω₁-1)*N^(ω₁-1) by
      rw [div_eq_mul_inv,mul_comm (N^(ω₁-1))]
      exact mul_le_mul_of_nonneg_right hTwo hPower.le).trans h
  have hElapsedLower : N^(ω₁-1)/(2*A^2) ≤ t-s := by
    calc
      _ = (N^(ω₁-1)/2)/(A^2) := by rw [div_div]
      _ ≤ target/(A^2) := div_le_div_of_nonneg_right hTargetLower (sq_nonneg A)
      _ ≤ target/(κ*A^2) := div_le_div_of_nonneg_left hTarget.le (mul_pos hκ (sq_pos_of_pos hA₀))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hκU (sq_nonneg A))
      _ ≤ _ := hsLower
  refine ⟨i₀,s,hNearest,(hBounds s hs).1,hsPos,hsLt,hsHalf,hsLo,hsHi,hsPow,
    (hBounds s hs).2,⟨hElapsedLower,hElapsedUpper⟩,hClock,hDensity⟩

end LevyProbe
