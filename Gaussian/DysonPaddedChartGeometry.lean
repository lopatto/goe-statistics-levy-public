module

public import Gaussian.DysonPaddedReferenceGhostBound
public import Gaussian.DysonPaddedLabelProfile

/-! The native local rank chart and its surrounding energy interval survive the exact padding. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Subtracting the ghost count takes each embedded label back to its
original real label, including both endpoints of the continuous chart. -/
theorem dysonPaddedRank_real_sub {n : ℕ} (center i : Fin (n+1)) :
    (dysonPaddedRank center i:ℝ)-((n-center.val:ℕ):ℝ) = (i:ℝ) := by
  rw [dysonPaddedRank_val,Nat.cast_add,add_sub_cancel_left]

/-- The exact translation of the chart transports both continuous and
discrete separation in the same energy window as the canonical center. -/
theorem dysonPaddedChart_geometry {n : ℕ} (center : Fin (n+1)) {lo hi : Fin (n+1)}
    (hi₀ : (center:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ))
    {f : ℝ → ℝ} (hC : ContinuousOn f (Icc (lo:ℝ) (hi:ℝ)))
    (hS : StrictMonoOn f (Icc (lo:ℝ) (hi:ℝ)))
    (x : Fin (n+1) → ℝ) {E R T r outer gap : ℝ}
    (hT : 0 ≤ T) (hGap : 0 ≤ gap) (hOuter : |E|+R < outer)
    (hCenter : f center = E)
    (hLeft : ∀ i < lo, x i < E-R) (hRight : ∀ i > hi, E+R < x i) :
    let a := dysonPaddedEnergyScale n
    let L := dysonPaddedRank center lo
    let H := dysonPaddedRank center hi
    let ψ (v : ℝ) := a*(f (v-((n-center.val:ℕ):ℝ))-E)
    let y := dysonPaddedCenteredInput center outer gap E x
    (∀ e ∈ Ioo (E-2*R) (E+2*R),
      f lo+Real.sqrt (T/a)+r ≤ e ∧ e+Real.sqrt (T/a)+r ≤ f hi) →
    (dysonPaddedRank center center:ℝ) ∈ Ioo (L:ℝ) (H:ℝ) ∧
    ContinuousOn ψ (Icc (L:ℝ) (H:ℝ)) ∧ StrictMonoOn ψ (Icc (L:ℝ) (H:ℝ)) ∧
    ψ (dysonPaddedRank center center) = 0 ∧
    (∀ j < L, y j < 0-a*R) ∧ (∀ j > H, 0+a*R < y j) ∧
    ∀ e ∈ Ioo (0-2*(a*R)) (0+2*(a*R)),
      ψ L+Real.sqrt (a*T)+a*r ≤ e ∧ e+Real.sqrt (a*T)+a*r ≤ ψ H := by
  intro a L H ψ y hPhysical
  let k := ((n-center.val:ℕ):ℝ)
  let g (v : ℝ) := v-k
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hRank (i : Fin (n+1)) : g (dysonPaddedRank center i) = (i:ℝ) :=
    dysonPaddedRank_real_sub center i
  have hMap : MapsTo g (Icc (L:ℝ) (H:ℝ)) (Icc (lo:ℝ) (hi:ℝ)) := by
    intro v hv
    rw [← hRank lo,← hRank hi]
    exact ⟨sub_le_sub_right hv.1 k,sub_le_sub_right hv.2 k⟩
  have hCenter' : (dysonPaddedRank center center:ℝ) ∈ Ioo (L:ℝ) (H:ℝ) := by
    have h₁ : lo < center := by exact_mod_cast hi₀.1
    have h₂ : center < hi := by exact_mod_cast hi₀.2
    exact ⟨by exact_mod_cast (dysonPaddedRank center).strictMono h₁,
      by exact_mod_cast (dysonPaddedRank center).strictMono h₂⟩
  have hC' : ContinuousOn ψ (Icc (L:ℝ) (H:ℝ)) :=
    ((hC.comp (continuous_id.sub continuous_const).continuousOn hMap).sub continuousOn_const).const_mul a
  have hS' : StrictMonoOn ψ (Icc (L:ℝ) (H:ℝ)) := by
    intro u hu v hv huv
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hS (hMap hu) (hMap hv)
      (sub_lt_sub_right huv k)) E) ha
  have hCenter₀ : ψ (dysonPaddedRank center center) = 0 := by
    change a*(f (g (dysonPaddedRank center center))-E) = 0
    rw [hRank,hCenter,sub_self,mul_zero]
  have hLeft' (j : Fin (2*n+1)) (hj : j < L) : y j < 0-a*R := by
    have hNative : dysonPaddedStart center outer gap x j < E-R := by
      by_cases hJ : j ∈ range (dysonPaddedRank center)
      · obtain ⟨i,rfl⟩ := hJ
        rw [dysonPaddedStart_native]
        exact hLeft i ((dysonPaddedRank center).lt_iff_lt.1 hj)
      · have hBelow : j.val < n-center.val := by
          have hj' : j.val < (dysonPaddedRank center lo).val := hj
          rw [dysonPaddedRank_val] at hj'
          rw [mem_range_dysonPaddedRank_iff] at hJ
          have hlo := lo.isLt
          omega
        have hOO := (neg_le_abs E).trans_lt (show |E| < outer-R by linarith only [hOuter])
        exact (dysonPaddedStart_left_le center outer hGap x hBelow).trans_lt (by linarith only [hOO])
    calc
      y j < a*((E-R)-E) := mul_lt_mul_of_pos_left (sub_lt_sub_right hNative E) ha
      _ = 0-a*R := by ring
  have hRight' (j : Fin (2*n+1)) (hj : H < j) : 0+a*R < y j := by
    have hNative : E+R < dysonPaddedStart center outer gap x j := by
      by_cases hJ : j ∈ range (dysonPaddedRank center)
      · obtain ⟨i,rfl⟩ := hJ
        rw [dysonPaddedStart_native]
        exact hRight i ((dysonPaddedRank center).lt_iff_lt.1 hj)
      · have hAbove : n-center.val+(n+1) ≤ j.val := by
          have hj' : (dysonPaddedRank center hi).val < j.val := hj
          rw [dysonPaddedRank_val] at hj'
          rw [mem_range_dysonPaddedRank_iff] at hJ
          omega
        have hOO := (le_abs_self E).trans_lt (show |E| < outer-R by linarith only [hOuter])
        exact (show E+R < outer by linarith only [hOO]).trans_le
          (le_dysonPaddedStart_right center outer hGap x hAbove)
    calc
      0+a*R = a*((E+R)-E) := by ring
      _ < y j := mul_lt_mul_of_pos_left (sub_lt_sub_right hNative E) ha
  refine ⟨hCenter',hC',hS',hCenter₀,hLeft',hRight',?_⟩
  intro e he
  have hSqrt : Real.sqrt (a*T) = a*Real.sqrt (T/a) := by
    rw [Real.sqrt_div hT,Real.sqrt_mul ha.le]
    have hA := Real.sqrt_pos.2 ha
    calc
      _ = (Real.sqrt a)^2*(Real.sqrt T/Real.sqrt a) := by field_simp
      _ = _ := by rw [Real.sq_sqrt ha.le]
  have hE : E+e/a ∈ Ioo (E-2*R) (E+2*R) := by
    have h₁ : -2*R < e/a := (lt_div_iff₀ ha).2 (by linarith only [he.1])
    have h₂ : e/a < 2*R := (div_lt_iff₀ ha).2 (by linarith only [he.2])
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have h := hPhysical _ hE
  have hDiv : a*(e/a) = e := by field_simp
  constructor
  · change a*(f (g (dysonPaddedRank center lo))-E)+_+_ ≤ _
    rw [hRank,hSqrt]
    have hMul := mul_le_mul_of_nonneg_left (sub_le_sub_right h.1 E) ha.le
    rw [add_sub_cancel_left,hDiv] at hMul
    convert hMul using 1
    ring
  · change _ ≤ a*(f (g (dysonPaddedRank center hi))-E)
    rw [hRank,hSqrt]
    have hMul := mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 E) ha.le
    convert hMul using 1
    rw [mul_sub,mul_add,mul_add,mul_add,hDiv]
    ring

end LevyProbe
