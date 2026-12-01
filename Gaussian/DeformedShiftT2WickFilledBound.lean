module

public import Gaussian.DeformedShiftT2ExpectedWickHolomorphy
public import Gaussian.DeformedShiftT2NativeWickPointwise
public import Gaussian.ShiftSpectralHorizontalDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual clipped Wick error bound persists at the filled
spectral diagonal, so it can be used pointwise on the closed contours. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Away from the spectral diagonal, filling the analytic value does
not change the actual measured Wick remainder. -/
theorem deformedShiftT2WickRemainderFilled_eq_of_ne
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ) {z q : ℂ}
    (hne : z ≠ q) :
    deformedShiftT2WickRemainderFilled u t f s z q =
      deformedShiftT2WickRemainderKernel u t f s z q := by
  rw [deformedShiftT2WickRemainderFilled,deformedShiftT2ExpectedWick_eq_linearWick_sum_of_ne _ _ _ _ hne,
    ← sub_div,← Finset.sum_sub_distrib]
  unfold deformedShiftT2WickRemainderKernel
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_div]

/-- The closed-contour bound follows from the measured off-diagonal
bound by approaching along the same physical height. -/
theorem norm_deformedShiftT2WickRemainderFilled_le_of_offDiagonal
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ)
    {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0)
    (hStab : 1-deformedShiftExpectedSchurResponse u t z ≠ 0)
    {a b M : ℝ} (hab : a < b) (hqE : q.re ∈ Icc a b)
    (hBound : ∀ v : ℂ, v.re ∈ Icc a b → v.im = q.im → z ≠ v →
      ‖deformedShiftT2WickRemainderKernel u t f s z v‖ ≤ M) :
    ‖deformedShiftT2WickRemainderFilled u t f s z q‖ ≤ M := by
  let F := deformedShiftT2WickRemainderFilled u t f s z
  change ‖F q‖ ≤ M
  let S : Set ℂ := {v | v.re ∈ Icc a b ∧ v.im = q.im}
  let H : Set (ℂ × ℂ) := {p | p.1.im ≠ 0 ∧ p.2.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t p.1 ≠ 0}
  let j (v : ℂ) := (z,v)
  have hMap : MapsTo j S H := by
    intro v hv
    have hEq : v.im = q.im := hv.2
    exact ⟨hz,by rw [hEq]; exact hq,hStab⟩
  have hG : ContinuousOn (fun p : ℂ × ℂ => deformedShiftT2WickRemainderFilled u t f s p.1 p.2) H :=
    (differentiableOn_deformedShiftT2WickRemainderFilled hn u hu ht hf s).continuousOn
  have hJ : ContinuousOn j S := (continuous_const.prodMk continuous_id).continuousOn
  have hF : ContinuousOn F S := by
    change ContinuousOn ((fun p : ℂ × ℂ => deformedShiftT2WickRemainderFilled u t f s p.1 p.2) ∘ j) S
    exact hG.comp hJ hMap
  have hP (v : ℂ) (hv : v.re ∈ Icc a b) (hvi : v.im = q.im) (hne : z ≠ v) : ‖F v‖ ≤ M :=
    (congrArg norm (deformedShiftT2WickRemainderFilled_eq_of_ne u t f s hne)).le.trans (hBound v hv hvi hne)
  exact norm_le_of_continuousOn_shiftHorizontal_off_point (z:=z) (q:=q) (F:=F) hab hqE hF hP

-- Matching the clipped native local-law budget specializes the common event at both heights.
set_option maxHeartbeats 800000 in
/-- The actual filled Wick error satisfies the native estimate even
at the equal spectral point. -/
theorem eventually_norm_deformedShiftT2WickRemainderFilled_le_native_contour
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ (s : ℝ) (z q : ℂ),
          z.re ∈ Icc (E₀-r/4) (E₀+r/4) → q.re ∈ Icc (E₀-r/4) (E₀+r/4) →
          2*(n : ℝ)^(4*δ-1) ≤ |z.im| → 2*(n : ℝ)^(4*δ-1) ≤ |q.im| →
          |z.im| ≤ H/2 → |q.im| ≤ H/2 →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let a := |z.im|
          let v := |q.im|
          let R := min (v/2) (r/4)
          let L₀ := a+t*(1/A)/2
          let L := v+t*(1/A)/2
          ‖deformedShiftT2WickRemainderFilled u t f s z q‖ ≤
            (4*A/(b/2))*(200*(K+3)^2/(N*a*L₀))*(
              t^2/(L*R^2)+t^2/(L^2*R)*(b⁻¹+7*(t/N)*Real.sqrt (N/v^3))) := by
  intro H b
  obtain ⟨W,hW,hRaw⟩ := eventually_norm_deformedShiftT2_wickRemainder_le_native_contour hδ hδ₄ hA
  obtain ⟨K₁,hK₁,C,hC,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  refine ⟨W,hW,?_⟩
  filter_upwards [hRaw,hLoop] with n hRaw hLoop
  obtain ⟨hn,hLoop⟩ := hLoop
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf s z q hzE hqE hzLo hqLo hzHi hqHi
    N K a v R L₀ L
  obtain ⟨ht,G,hG,hProb,hEvent⟩ := hLoop u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨ha,ha₁,hNZ,hKZ,hRZ,hRZη,hClipZ,hWardZ,hFreeLoZ,hFreeHiZ,hRespZ,hStabZ,_⟩ :=
    hEvent z hzE hzLo hzHi
  have hq : q.im ≠ 0 := abs_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 2)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).trans_le hqLo)
  have hStab : 1-deformedShiftExpectedSchurResponse u t z ≠ 0 :=
    norm_pos_iff.mp ((half_pos hb).trans_le hStabZ)
  refine norm_deformedShiftT2WickRemainderFilled_le_of_offDiagonal hn u hu ht hf s
    (abs_pos.mp ha) hq hStab (by linarith only [hr]) hqE ?_
  intro w hw hwi hzw
  have hwLo : 2*(n:ℝ)^(4*δ-1) ≤ |w.im| := by rw [hwi]; exact hqLo
  have hwHi : |w.im| ≤ H/2 := by rw [hwi]; exact hqHi
  have h := hRaw u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf s z w
    hzE hw hzLo hwLo hzHi hwHi hzw
  dsimp only at h
  rw [hwi] at h
  exact h

end LevyProbe
