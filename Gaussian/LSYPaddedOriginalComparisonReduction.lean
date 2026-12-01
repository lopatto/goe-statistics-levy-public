module

public import Gaussian.LSYExactAffineComparisonWindow
public import Gaussian.LSYPaddedDeterministicEndpointEstimates
public import Gaussian.LSYPaddedEndpointTranslationWindow
public import Gaussian.LSYOriginalPaddedEndpointLimit

/-! The original fixed-energy statement follows from its exact padded comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- The deformed rank and the standard GOE median are aligned to the
middle rank of the enlarged interpolation. -/
def lsyPaddedComparisonCenters {n : ℕ} (i : Fin (n+1)) (b : Bool) : Fin (n+1) :=
  if b then i else ⟨n/2,by omega⟩

/-- Eventual exact affine startup and clock data used by both the native
and padded formulations of the deterministic comparison. -/
def LSYDeterministicComparisonData (d A ω₁ : ℝ) (x : ∀ n, UpperEntries (n+1))
    (G g s time E : ℕ → ℝ) (i : ∀ n, Fin (n+1)) : Prop :=
  ∀ᶠ n in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      G n ∈ Ioc 0 (N^(-d)) ∧ g n ∈ Icc (N^(d-1)) (N^(-d)) ∧
      RegularAt (x n) 0 (G n) (g n) 10 A ∧ ‖x n‖ ≤ N^A ∧
      (∀ p q, p ≠ q → symmetricFill (x n) p q = 0) ∧
      0 < s n ∧ N^d*g n ≤ s n ∧ s n+time n ≤ N^(-d)*(G n)^2 ∧ s n+time n ≤ 1 ∧
      0 < time n ∧ time n ≤ 2*N^(ω₁-1) ∧ dysonPaddedEnergyScale n*time n = M^(ω₁-1) ∧
      freeClassicalLocation (x n) (s n) (i n) = 0 ∧ freeDensity (x n) (s n) 0 = semicircleDensity 0 ∧
      freeClassicalLocation (x n) (s n+time n) (i n) = E n ∧ |E n| ≤ G n/8 ∧
      |M*semicircleDensity 0*(dysonPaddedEnergyScale n*E n)| ≤ M^(1/4:ℝ)

/-- The comparison supplied by the centered homogenization and shift removal
of LSY v4. It concerns the actual unconditioned padded Gaussian laws,
with the exact nominal clock and the actual two fixed-energy observations. -/
def LSYPaddedDeterministicComparison (d A ω₁ : ℝ) : Prop :=
  ∀ (x : ∀ n, UpperEntries (n+1)) (G g s time E : ℕ → ℝ) (i : ∀ n, Fin (n+1)),
  LSYDeterministicComparisonData d A ω₁ x G g s time E i →
  let ν (n : ℕ) := lsyPaddedEndpointLaw (x n) (s n) (((2*n+1:ℕ):ℝ)^(ω₁-1))
    (lsyPaddedComparisonCenters (i n)) (2*((n+1:ℕ):ℝ)^(max (A+3) 5+200)) (((n+1:ℕ):ℝ)^5)
  ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    Tendsto (fun n => factorialTest (ν n true) (dysonPaddedEnergyScale n*E n) (semicircleDensity 0) F-
      factorialTest (ν n false) 0 (semicircleDensity 0) F) atTop (𝓝 0)

private theorem exists_eventually_select {β : ℕ → Type*} [∀ n, Nonempty (β n)]
    {p : ∀ n, β n → Prop} (h : ∀ᶠ n in atTop, ∃ b, p n b) :
    ∃ f : ∀ n, β n, ∀ᶠ n in atTop, p n (f n) := by
  classical
  let f (n : ℕ) : β n := if hn : ∃ b, p n b then hn.choose else Classical.choice inferInstance
  exact ⟨f,h.mono fun n hn => by simpa only [f,dite_eq_left hn] using hn.choose_spec⟩

/-- An exact deterministic reduction of `GaussianFlowAtZero` to the source's
padded centered comparison, with no restriction on original dimension,
original regularity constants, or admissible total time. -/
theorem gaussianFlowAtZero_of_lsy_padded_deterministic_comparison (goeCompact : GOECompactBound)
    (hPadded : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ω₀ ω₁ : ℝ,
      ω₀ ≤ 1 ∧ ω₀ ≤ 2*δ ∧ 0 < ω₁ ∧ ω₁ < ω₀/3 ∧ ω₁ < δ/8 ∧ ω₁ < 1/4 ∧
      ∀ A : ℝ, 1 < A → LSYPaddedDeterministicComparison (δ/8) A ω₁) :
    GaussianFlowAtZero := by
  intro u δ A g G t hδ hδ₁ hA hData
  obtain ⟨ω₀,ω₁,hω₀₁,hω₀,hω₁,hω₁₀,hωδ,hωβ,hPadded⟩ := hPadded δ hδ hδ₁
  have hGap : ω₁ < ω₀ := by linarith only [hω₁,hω₁₀]
  have hω₁₁ : ω₁ < 1 := hωβ.trans (by norm_num)
  let d := δ/8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,Q,C,hB,hQ,hC,hWindow⟩ := exists_eventually_lsy_exact_affine_comparison_window
    hδ hA hω₀ hω₁ hω₁₁ hGap
  let p (n : ℕ) (r : Fin (n+1) × ℝ) := lsyExactAffineComparisonAt (u (n+1)) (G (n+1)) (g (n+1)) (t (n+1))
    d A B Q C ω₀ ω₁ r.1 r.2
  have hExists : ∀ᶠ n in atTop, ∃ r, p n r := by
    filter_upwards [hWindow,(tendsto_add_atTop_nat 1).eventually hData] with n hn hD
    obtain ⟨hDiag,hg,_,hG,hGUp,hReg,htLo,htHi⟩ := hD
    obtain ⟨i,s,hs⟩ := hn (u (n+1)) (G (n+1)) (g (n+1)) (t (n+1)) hG hGUp hg hReg htLo htHi hDiag
    exact ⟨(i,s),hs⟩
  obtain ⟨r,hSelected⟩ := exists_eventually_select hExists
  let i (n : ℕ) := (r n).1
  let s (n : ℕ) := (r n).2
  let ρ := semicircleDensity 0
  let γ (n : ℕ) := freeClassicalLocation (u (n+1)) (t (n+1)) (i n)
  let b (n : ℕ) := freeClassicalLocation (u (n+1)) (s n) (i n)
  let density (n : ℕ) := freeDensity (u (n+1)) (s n) (b n)
  let a (n : ℕ) := density n/ρ
  let x (n : ℕ) := a n • centeredDiagonalEntries (b n) (u (n+1))
  let bulk (n : ℕ) := a n*(G (n+1)/(4*A))
  let height (n : ℕ) := a n*g (n+1)
  let start (n : ℕ) := a n^2*s n
  let finish (n : ℕ) := a n^2*t (n+1)
  let h (n : ℕ) := a n^2*(t (n+1)-s n)
  let E (n : ℕ) := a n*(γ n-b n)
  let ν (n : ℕ) := lsyPaddedEndpointLaw (x n) (start n) (((2*n+1:ℕ):ℝ)^(ω₁-1))
    (lsyPaddedComparisonCenters (i n)) (2*((n+1:ℕ):ℝ)^(max (B+3) 5+200)) (((n+1:ℕ):ℝ)^5)
  obtain ⟨K,hK,hTranslation⟩ := exists_eventually_lsy_padded_endpoint_translation_window hd hB hω₁ hωβ
  have hPrepared := hPadded B hB x bulk height start h E i
  have hLimit := hPrepared (by
    filter_upwards [hSelected,hTranslation] with n hn hTranslation
    obtain ⟨_,_,_,_,_,_,_,_,_,hBulk,hHeight,hReg,hNorm,hDiag,hStart,hFinish,hStart₀,hFinish₁,
      hSum,hh,hhN,hClock,hCenter,hMatch,hE,hE₁⟩ := hn
    have hN : 1 ≤ (((n+1:ℕ):ℝ)) := by exact_mod_cast Nat.succ_pos n
    have hG₁ := hBulk.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hd.le))
    change start n+h n = finish n at hSum
    change freeClassicalLocation (x n) (finish n) (i n) = E n at hE
    have hST : start n ≤ finish n := by rw [← hSum]; exact le_add_of_nonneg_right hh.le
    have hShift := (hTranslation (x n) (bulk n) (height n) (start n) (finish n) (h n)
      hBulk.1 hG₁ hHeight.1 hReg hDiag hStart.1 hST hFinish.2 hSum hhN (i n) hCenter).2
    rw [hE] at hShift
    refine ⟨hBulk,hHeight,hReg,hNorm,hDiag,hStart₀,hStart.1,?_,?_,hh,hhN,hClock,hCenter,hMatch,?_,hE₁,hShift⟩
    · rw [hSum]; exact hFinish.2
    · rw [hSum]; exact hFinish₁
    · rw [hSum]; exact hE)
  have hClock := hSelected.mono fun n hn => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh,hhN,_,_,_,_,_⟩ := hn
    exact And.intro hh.le hhN
  let γ' (n : ℕ) := γ (n-1)
  let b' (n : ℕ) := b (n-1)
  let ρ' (n : ℕ) := density (n-1)
  have hDensity : ∀ᶠ n in atTop, let target := freeDensity (u n) (t n) 0
      0 < ρ' n ∧ 0 < target ∧ |target/ρ' n-1| ≤ C*(n:ℝ)^(-((ω₀-ω₁)/2)) ∧ |(n:ℝ)*target*γ' n| ≤ C := by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hSelected,eventually_ge_atTop (1:ℕ)] with n hn hOne
    cases n with
    | zero => omega
    | succ n =>
      change p (n.succ-1) (r (n.succ-1)) at hn
      rw [Nat.succ_sub_one] at hn
      obtain ⟨_,_,_,_,_,hρ₀,hρ,hR,hShift,_⟩ := hn
      have hExp : -(ω₀-ω₁)/2 = -((ω₀-ω₁)/2) := by ring
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,ρ',γ',hExp] using
        And.intro hρ₀ (And.intro hρ (And.intro hR hShift))
  have hMain := lsy_original_endpoint_of_padded_comparison goeCompact u t γ' b' ρ' h
    (fun n => ν n true) (fun n => ν n false) hC.le (half_pos (sub_pos.mpr hGap)) hω₁₁ hDensity hClock
  have hReturn := hMain (by
    intro k hk F hF hFc
    obtain ⟨S,W,hS,hW,L,hTest,hSupport,hLip⟩ := exists_compactSmoothFactorialTest_bounds (hF.of_le (by simp)) hFc
    let q := min d (min (ω₀/2) (1/((k:ℝ)+1)))
    have hq : 0 < q := lt_min hd (lt_min (by linarith only [hGap,hω₁]) (by positivity))
    have hqδ : q ≤ d := min_le_left _ _
    have hq₀ : q ≤ ω₀/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hqK : q*(k:ℝ) < 99 := by
      have hqK' := (min_le_right d _).trans (min_le_right (ω₀/2) (1/((k:ℝ)+1)))
      refine (mul_le_mul_of_nonneg_right hqK' (Nat.cast_nonneg k)).trans_lt ?_
      rw [one_div_mul_eq_div]
      have hκ : (k:ℝ)+1 > 0 := by positivity
      apply (div_lt_iff₀ hκ).2
      nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
    let D := (k:ℝ)+1
    have hD : (k:ℝ) < D := lt_add_one _
    refine ⟨q,D,W,L,hqK,hD,?_⟩
    have hCompare := eventually_lsy_padded_deterministic_endpoint_tests (D:=D) hd hB hω₀₁ hω₁₀ (half_pos hq)
      (half_lt_self hq) hqδ hq₀ (by unfold D; positivity) hLip hTest hSupport
    filter_upwards [hSelected,hCompare] with n hn hCompare
    obtain ⟨_,_,_,_,_,_,_,_,_,hBulk,hHeight,hReg,hNorm,hDiag,_,hFinish,hStart₀,hFinish₁,
      hSum,hh,hhN,hExact,_,_,hE,hE₁⟩ := hn
    have hN : 1 ≤ (((n+1:ℕ):ℝ)) := by exact_mod_cast Nat.succ_pos n
    have hG₁ := hBulk.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hd.le))
    change freeClassicalLocation (x n) (finish n) (i n) = E n at hE
    have hNear : |freeClassicalLocation (x n) (finish n) (i n)| ≤ bulk n/8 := by rw [hE]; exact hE₁
    have h := hCompare (x n) (bulk n) (height n) (start n) (finish n) (h n) hStart₀ hFinish₁
      hBulk.1 hG₁ hHeight.1 hReg hDiag hNorm hSum hh hhN hExact hFinish.1 hFinish.2 (i n) ⟨n/2,by omega⟩ hNear
    dsimp only at h
    have hCenters : (fun b : Bool => if b then i n else (⟨n/2,by omega⟩ : Fin (n+1))) =
        lsyPaddedComparisonCenters (i n) := rfl
    rw [hE,hCenters] at h
    simpa only [b',ρ',γ',Nat.add_sub_cancel,x,finish,a,ρ,ν,E] using h) (by
      intro k hk F hF hFc
      simpa only [b',ρ',γ',Nat.add_sub_cancel] using hLimit k hk F hF hFc)
  exact ⟨hReturn.1,fun k hk F hF hFc => by
    simpa only [factorialTest,sub_zero] using hReturn.2 k hk F hF hFc⟩

end LevyProbe
