module

public import Gaussian.ShortRangeNativeCutoffProfiles
public import Gaussian.ShortRangeComparisonTimeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three physical windows used by the homogenization comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The short-mask clocks for initial regularization, the comparison
average, and the final propagation, respectively. -/
def shortRangeComparisonClockExponent (ω₁ ε₂ : ℝ) (k : Fin 3) : ℝ :=
  ![9*ω₁/10,ω₁,ω₁-ε₂] k

/-- A same-kernel peak estimate and the three clock-specific bounds
supply all initial, long, and late row or column estimates needed in
the physical comparison. The late estimate uses the original row. -/
theorem shortRangeComparison_native_kernel_windows
    {n : ℕ} {ω₁ ε₂ η peak tail : ℝ} {ell focus : ℕ} (center : Fin n)
    (U : ℝ → ℝ → Fin n → Fin n → ℝ) (hN : 1 < (n:ℝ))
    (_hε : 0 < ε₂) (hSize : 6 ≤ (n:ℝ)^ε₂) :
    let N := (n:ℝ)
    let G := N^η
    let first := N^(9*ω₁/10-1)
    let t₁ := N^(ω₁-1)
    let t₂ := N^(-ε₂)*t₁
    2*first ≤ t₁/4 → 2*t₁ ≤ 1 → 2*N*t₁ ≤ (ell:ℝ) →
    (∀ s t, (s,t) ∈ shortRangeTimeTriangle 0 (2*t₁) → s < t → t-s ≤ 1 → N*(t-s) ≤ (ell:ℝ) →
      ∀ i j : Fin n, Nat.dist i.val center.val ≤ focus ∨ Nat.dist j.val center.val ≤ focus →
        U s t i j ≤ peak*G^2/(N*(t-s))) →
    (∀ k s t, (s,t) ∈ shortRangeTimeTriangle 0 (2*t₁) →
      t-s ∈ Icc (N^(shortRangeComparisonClockExponent ω₁ ε₂ k-1)/2)
        (2*N^(shortRangeComparisonClockExponent ω₁ ε₂ k-1)) →
      ∀ i j : Fin n, Nat.dist i.val center.val ≤ focus ∨ Nat.dist j.val center.val ≤ focus →
        G^3*(N*(t-s)) < (Nat.dist i.val j.val:ℝ) →
        U s t i j ≤ tail*(N*(t-s))/(Nat.dist i.val j.val:ℝ)^2) →
    (∀ a : Fin n, Nat.dist a.val center.val ≤ focus →
      (∀ t ∈ Icc first (2*t₁), ∀ j, U 0 t j a ≤ peak*G^2/(N*t)) ∧
      (∀ s ∈ Icc first (2*first), ∀ j, G^3*(N*s) < (Nat.dist j.val a.val:ℝ) →
        U 0 s j a ≤ tail*(N*s)/(Nat.dist j.val a.val:ℝ)^2) ∧
      (∀ t ∈ Icc (t₁/2) (2*t₁), ∀ j, G^3*(N*t) < (Nat.dist j.val a.val:ℝ) →
        U 0 t j a ≤ tail*(N*t)/(Nat.dist j.val a.val:ℝ)^2)) ∧
    (∀ i : Fin n, Nat.dist i.val center.val ≤ focus →
      ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), ∀ u ∈ Icc (T-2*t₂) (T-t₂),
      (∀ j, U u T i j ≤ peak*G^2/(N*(T-u))) ∧
      (∀ j, G^3*(N*(T-u)) < (Nat.dist i.val j.val:ℝ) →
        U u T i j ≤ tail*(N*(T-u))/(Nat.dist i.val j.val:ℝ)^2)) := by
  intro N G first t₁ t₂ hEarly hT₁ hEll hPeak hFar
  have hN₀ := zero_lt_one.trans hN
  have hFirst : 0 < first := Real.rpow_pos_of_pos hN₀ _
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have ht₂ : 0 < t₂ := mul_pos (Real.rpow_pos_of_pos hN₀ _) ht₁
  have ht₂Size : 6*t₂ ≤ t₁ := by
    have hi : (N^ε₂)⁻¹ ≤ (6:ℝ)⁻¹ := (inv_le_inv₀ (Real.rpow_pos_of_pos hN₀ _) (by norm_num)).mpr hSize
    have q := mul_le_mul_of_nonneg_right hi ht₁.le
    unfold t₂
    rw [Real.rpow_neg hN₀.le]
    linarith only [q]
  have ht₂Clock : t₂ = N^(ω₁-ε₂-1) := by
    unfold t₂ t₁
    rw [← Real.rpow_add hN₀,show -ε₂+(ω₁-1)=ω₁-ε₂-1 by ring]
  have hCount {s t : ℝ} (h : t-s ≤ 2*t₁) : N*(t-s) ≤ (ell:ℝ) := by
    calc
      _ ≤ N*(2*t₁) := mul_le_mul_of_nonneg_left h hN₀.le
      _ ≤ _ := by rw [← mul_assoc,mul_comm N 2]; exact hEll
  constructor
  · intro a ha
    refine ⟨?_,?_,?_⟩
    · intro t ht j
      have ht₀ := hFirst.trans_le ht.1
      have htri : (0,t) ∈ shortRangeTimeTriangle 0 (2*t₁) := ⟨le_rfl,ht₀.le,ht.2⟩
      simpa only [sub_zero] using
        hPeak 0 t htri ht₀ (by simpa only [sub_zero] using ht.2.trans hT₁)
          (hCount (by simpa only [sub_zero] using ht.2)) j a (Or.inr ha)
    · intro s hs j hDist
      have hs₀ := hFirst.trans_le hs.1
      have htri : (0,s) ∈ shortRangeTimeTriangle 0 (2*t₁) :=
        ⟨le_rfl,hs₀.le,by linarith only [hs.2,hEarly,ht₁]⟩
      have hWindow : s-0 ∈ Icc (N^(shortRangeComparisonClockExponent ω₁ ε₂ 0-1)/2)
          (2*N^(shortRangeComparisonClockExponent ω₁ ε₂ 0-1)) := by
        change s-0 ∈ Icc (first/2) (2*first)
        rw [sub_zero]
        exact ⟨by linarith only [hs.1,hFirst],hs.2⟩
      simpa only [sub_zero] using
        hFar 0 0 s htri hWindow j a (Or.inr ha) (by simpa only [sub_zero] using hDist)
    · intro t ht j hDist
      have ht₀ := (half_pos ht₁).trans_le ht.1
      have htri : (0,t) ∈ shortRangeTimeTriangle 0 (2*t₁) := ⟨le_rfl,ht₀.le,ht.2⟩
      have hWindow : t-0 ∈ Icc (N^(shortRangeComparisonClockExponent ω₁ ε₂ 1-1)/2)
          (2*N^(shortRangeComparisonClockExponent ω₁ ε₂ 1-1)) := by
        change t-0 ∈ Icc (t₁/2) (2*t₁)
        simpa only [sub_zero] using ht
      simpa only [sub_zero] using
        hFar 1 0 t htri hWindow j a (Or.inr ha) (by simpa only [sub_zero] using hDist)
  · intro i hi T hT u hu
    have hTri : (u,T) ∈ shortRangeTimeTriangle 0 (2*t₁) :=
      ⟨by linarith only [hT.1,hu.1,ht₂Size,ht₁],by linarith only [hu.2,ht₂],
        by linarith only [hT.2,ht₂Size,ht₁]⟩
    have hdu : t₂ ≤ T-u := by linarith only [hu.2]
    have hdU : T-u ≤ 2*t₂ := by linarith only [hu.1]
    have hd : T-u ≤ 2*t₁ := by linarith only [hdU,ht₂Size,ht₁]
    have hWindow : T-u ∈ Icc (N^(shortRangeComparisonClockExponent ω₁ ε₂ 2-1)/2)
        (2*N^(shortRangeComparisonClockExponent ω₁ ε₂ 2-1)) := by
      change T-u ∈ Icc (N^(ω₁-ε₂-1)/2) (2*N^(ω₁-ε₂-1))
      rw [← ht₂Clock]
      exact ⟨by linarith only [hdu,ht₂],hdU⟩
    exact ⟨fun j => hPeak u T hTri (by linarith only [hdu,ht₂]) (hd.trans hT₁) (hCount hd) i j (Or.inl hi),
      fun j hj => hFar 2 u T hTri hWindow i j (Or.inl hi) hj⟩

end LevyProbe
