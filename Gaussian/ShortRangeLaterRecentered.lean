module

public import Gaussian.ShortRangeAnchoredDrift
public import Gaussian.ShortRangeShiftedPrefix

/-! The exact recentered particle equation on any deterministic finite-speed window. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal Interval

namespace LevyProbe

/-- Moving to a deterministic later window and subtracting a common moving center
preserves the shortened reciprocal drift and replaces the noise by its true increment. -/
theorem AdditiveDriftWindowSolves.shortRange_later_recentered_equation
    {n : ℕ} {q U T : ℝ≥0} (hqU : q+U ≤ T) (J : Fin n → Finset (Fin n)) (N : ℝ)
    {z : Fin n → ℝ} {W F X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeMaskedDysonRepulsion J N) z
      (W+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) F) X)
    (hSimple : ∀ t, Function.Injective (X t))
    (center : C(Icc (0:ℝ) (T:ℝ),ℝ)) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (hCenter : ∀ s t : Icc (0:ℝ) (T:ℝ), center t-center s = ∫ u in s.val..t.val, θ u)
    (B : Fin n → ℝ≥0 → ℝ) (σ : ℝ)
    (hW : ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, W t i = σ*B i t.val.toNNReal) :
    let Y := dysonWindowLater hqU (X-dysonWindowCommonRate n center)
    let x := extendDysonWindowPath (NNReal.coe_nonneg U) Y
    let D (s : ℝ) (i : Fin n) := shortRangeAnchoredDrift J N (x s)
      (extendDysonWindowPath (NNReal.coe_nonneg T) F (s+(q:ℝ))) (θ (s+(q:ℝ))) i
    (Y ∈ shortRangeDistinctParticlePaths n 0 U) ∧
    ∀ s ∈ Icc (0:ℝ) U, ∀ i,
      x s i = x 0 i+σ*(B i (q+s.toNNReal)-B i q)+∫ u in (0:ℝ)..s, D u i := by
  intro Y x D
  let hT := NNReal.coe_nonneg T
  let hU := NNReal.coe_nonneg U
  let center' (s : ℝ) := center (projIcc (0:ℝ) T hT s)
  let y (s : ℝ) (i : Fin n) := extendDysonWindowPath hT X s i-center' s
  have hqU' : (q:ℝ)+(U:ℝ) ≤ T := by exact_mod_cast hqU
  have hMem (s : ℝ) (hs : s ∈ Icc 0 (U:ℝ)) : s+(q:ℝ) ∈ Icc 0 (T:ℝ) :=
    ⟨add_nonneg hs.1 q.coe_nonneg, by linarith only [hs.2,hqU']⟩
  have hY (s : ℝ) (hs : s ∈ Icc 0 (U:ℝ)) : x s = y (s+(q:ℝ)) := by
    unfold x
    rw [extendDysonWindowPath_of_mem hU _ hs]
    unfold y center'
    rw [extendDysonWindowPath_of_mem hT _ (hMem s hs),projIcc_of_mem hT (hMem s hs)]
    rfl
  refine ⟨?_,?_⟩
  · intro t i j ht
    let a : Icc (0:ℝ) (T:ℝ) := ⟨t.val+(q:ℝ),hMem t.val t.property⟩
    apply hSimple a
    have hEq : X a i-center a = X a j-center a := ht
    linarith only [hEq]
  · intro s hs i
    have hq : (q:ℝ) ∈ Icc 0 (T:ℝ) := by simpa only [zero_add] using hMem 0 (left_mem_Icc.2 hU)
    have hqS := hMem s hs
    have hCenter' : center' (s+(q:ℝ))-center' q = ∫ u in (q:ℝ)..s+q, θ u := by
      unfold center'
      rw [projIcc_of_mem hT hq,projIcc_of_mem hT hqS]
      exact hCenter _ _
    have hEquation := hX.shortRange_recentered_sub_eq_integral J N hSimple hq hqS center' θ hθ hCenter' i
    have hWq : extendDysonWindowPath hT W q i = σ*B i q := by
      rw [extendDysonWindowPath_of_mem hT W hq,hW]
      simp
    have hWs : extendDysonWindowPath hT W (s+(q:ℝ)) i = σ*B i (q+s.toNNReal) := by
      rw [extendDysonWindowPath_of_mem hT W hqS,hW]
      congr 2
      apply NNReal.eq
      simp only [Real.coe_toNNReal _ (add_nonneg hs.1 q.coe_nonneg),NNReal.coe_add,Real.coe_toNNReal _ hs.1]
      exact add_comm _ _
    let D₀ (u : ℝ) := shortRangeAnchoredDrift J N (y u) (extendDysonWindowPath hT F u) (θ u) i
    have hInt : (∫ u in (0:ℝ)..s, D u i) = ∫ u in (q:ℝ)..s+q, D₀ u := by
      have hChange := intervalIntegral.integral_comp_add_right (a:=0) (b:=s) D₀ (q:ℝ)
      rw [zero_add] at hChange
      rw [← hChange]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      dsimp only [D,D₀]
      rw [hY t (Icc_subset_Icc_right hs.2 ht)]
    rw [hY s hs,hY 0 (left_mem_Icc.2 hU),zero_add,hInt]
    change y (s+(q:ℝ)) i-y q i = (extendDysonWindowPath hT W (s+(q:ℝ)) i-
      extendDysonWindowPath hT W q i)+(∫ u in (q:ℝ)..s+q, D₀ u) at hEquation
    rw [hWs,hWq] at hEquation
    linarith only [hEquation]

end LevyProbe
