module

public import Gaussian.NativeInitialRankRigidity

/-! The starting deformed rank law in the form used by LSY Appendix A. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The same native rigidity controls ranks selected by their physical
classical locations, as required in the initial mixed spectral chart. -/
theorem eventually_gaussianFrom_classical_bulk_rigidity_arbitraryPowerTail
    {δ A q ε D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q) (hq₁ : q < 1)
    (hε : 0 < ε) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ → RegularAt u 0 r η₀ 10 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {x | ∃ i : Fin n,
        freeClassicalLocation u s i ∈ Icc (-(q*r)) (q*r) ∧ (n : ℝ)^(ε-1) ≤
          |ascendingGOEEigenvalue x i-freeClassicalLocation u s i|} ≤ (n : ℝ)^(-D) := by
  let q' := (q+1)/2
  have hq₀ : q < q' := by unfold q'; linarith only [hq₁]
  have hq' : q' < 1 := by unfold q'; linarith only [hq₁]
  let a := (q'-q)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hq₀)
  have hDecay := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_le_const ha
  filter_upwards [eventually_gaussianFrom_initial_bulk_rigidity_arbitraryPowerTail hδ hA (hq.trans hq₀)
    hq' hε hD,eventually_ge_atTop (1 : ℕ),hDecay] with n hNative hn hDecay
  intro u r η₀ s hr hr₁ hη₀ hReg hs₀ hs₁ hDiag
  have hn₀ : 0 < n := hn
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hη : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη).trans_le hs₀
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  refine (measureReal_mono ?_).trans (hNative u r η₀ s hr hr₁ hη₀ hReg hs₀ hs₁ hDiag)
  rintro X ⟨i,hC,hFail⟩
  have hPower : Real.sqrt (N^(-δ)) = N^(-(δ/2)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  have hW := Real.sqrt_le_sqrt hs₁
  change Real.sqrt s ≤ Real.sqrt (N^(-δ)*r^2) at hW
  rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hr.le,hPower] at hW
  have hΔ : 2*Real.sqrt s ≤ (q'-q)*r := by
    change N^(-(δ/2)) ≤ a at hDecay
    have h := hW.trans (mul_le_mul_of_nonneg_right hDecay hr.le)
    unfold a at h
    linarith only [h]
  have hNear := abs_le.mp (abs_freeClassicalLocation_sub_initial_le_two_sqrt hn₀ u hs i)
  have hT : ascendingGOEEigenvalue u i ∈ Icc (-(q'*r)) (q'*r) := by
    refine ⟨?_,?_⟩ <;> nlinarith only [hC.1,hC.2,hΔ,hNear.1,hNear.2]
  exact ⟨i,hT,hFail⟩

end LevyProbe
