module

public import Gaussian.LSYFixedOriginAnnularGrid
public import Gaussian.ShortRangeParticleKernelMap

/-! The native classical observations supply the geometric input to homogenization. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The measured absolute reference is recentered at the actual origin.
Its signed flat grid, two-sided broad spacing and shortened rigidity
supply all four reference estimates with a single explicit tolerance. -/
theorem lsy_nativeGood_reference_fields
    {n outerLeft outerRight : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (path Γ : ShortRangeParticlePath n 0 T) (center : Fin n)
    {ωA ωℓ η ρ floor cap C rigidWide W : ℝ}
    (hη : 0 ≤ η) (hFloor : 0 < floor) (hρ : floor ≤ ρ) (hCap : 0 < cap)
    (hC : 0 ≤ C) (hWide₀ : 0 ≤ rigidWide)
    (hNear : ∀ j : Fin n, Nat.dist j.val center.val ≤ ⌊(n:ℝ)^ωA⌋₊+⌊(n:ℝ)^ωℓ⌋₊ →
      |(j:ℝ)-(center:ℝ)| ≤ W ∧ j.val ∈ Icc outerLeft outerRight)
    (hFlat : ∀ t : Icc (0:ℝ) T, ∀ j : Fin n, |(j:ℝ)-(center:ℝ)| ≤ W →
      |Γ t j-Γ t center-(((j:ℝ)-(center:ℝ))/(n:ℝ))/ρ| ≤ C/(n:ℝ))
    (hWide : ∀ t : Icc (0:ℝ) T, ∀ j : Fin n, j.val ∈ Icc outerLeft outerRight →
      |path t j-(Γ t j-Γ t center)| ≤ rigidWide*(n:ℝ)^(η-1))
    (hSpacing : ∀ t : Icc (0:ℝ) T, ∀ i j : Fin n,
      i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      |Γ t i-Γ t j| ≤ ((1/floor)/(n:ℝ))*(Nat.dist i.val j.val:ℝ) ∧
      (Nat.dist i.val j.val:ℝ) ≤ ((n:ℝ)*cap)*|Γ t i-Γ t j|) :
    let N := (n:ℝ)
    let reference (s : ℝ) (i : Fin n) :=
      Γ (projIcc 0 T hT s) i-Γ (projIcc 0 T hT s) center
    let rigidFlat := max 1 (cap/floor)*(C+rigidWide)
    let mesh := (N*ρ)⁻¹
    let outerMesh := (N*cap)⁻¹
    let δ := rigidFlat*N^η/N
    (∀ t : Icc (0:ℝ) T, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |path t i-reference t.val i| ≤ rigidWide*N^(η-1)) ∧
    (∀ t : Icc (0:ℝ) T, ∀ i : Fin n,
      Nat.dist i.val center.val ≤ ⌊N^ωA⌋₊+⌊N^ωℓ⌋₊ →
      |path t i-flatParticleGrid (-(center.val:ℝ)*mesh) mesh i| ≤ δ) ∧
    (∀ t : Icc (0:ℝ) T, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |path t i-reference t.val i| ≤ δ*(outerMesh/mesh)) ∧
    (∀ t : Icc (0:ℝ) T, ∀ i j : Fin n,
      i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      outerMesh*(Nat.dist i.val j.val:ℝ) ≤ |reference t.val i-reference t.val j| ∧
      |reference t.val i-reference t.val j| ≤ (N*floor)⁻¹*(Nat.dist i.val j.val:ℝ)) := by
  intro N reference rigidFlat mesh outerMesh δ
  have hn : 0 < n := Nat.zero_lt_of_lt center.isLt
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hρ₀ := hFloor.trans_le hρ
  have hPow : 1 ≤ N^η := Real.one_le_rpow hN₁ hη
  have hScale : N^(η-1) = N^η/N := by rw [Real.rpow_sub hN,Real.rpow_one]
  have hRef (t : Icc (0:ℝ) T) (i : Fin n) : reference t.val i = Γ t i-Γ t center := by
    unfold reference
    rw [projIcc_of_mem hT t.property,Subtype.eta]
  let budget := (C+rigidWide)*N^η/N
  have hBudgetTerm : C/N ≤ C*(N^η/N) := by
    have h := mul_le_mul_of_nonneg_left hPow hC
    rw [mul_one] at h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hN.le
  have hBudget : C/N+rigidWide*N^(η-1) ≤ budget := by
    rw [hScale]
    unfold budget
    calc
      _ ≤ C*(N^η/N)+rigidWide*(N^η/N) := add_le_add hBudgetTerm le_rfl
      _ = _ := by ring
  have hB₀ : 0 ≤ budget := by unfold budget; positivity
  have hWideBudget : rigidWide*N^(η-1) ≤ budget :=
    (le_add_of_nonneg_left (div_nonneg hC hN.le)).trans hBudget
  have hδ : δ = max 1 (cap/floor)*budget := by unfold δ rigidFlat budget; ring
  have hRatio : outerMesh/mesh = ρ/cap := by
    unfold outerMesh mesh
    field_simp [hN.ne',hρ₀.ne',hCap.ne']
  have hWiden : 1 ≤ max 1 (cap/floor)*(ρ/cap) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hCap).2
    rw [one_mul]
    calc
      cap = (cap/floor)*floor := (div_mul_cancel₀ _ hFloor.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hρ hFloor.le (by positivity)
  have hError : budget ≤ δ := by
    rw [hδ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (cap/floor)) hB₀
  have hOut : budget ≤ δ*(outerMesh/mesh) := by
    rw [hRatio,hδ,show max 1 (cap/floor)*budget*(ρ/cap) = (max 1 (cap/floor)*(ρ/cap))*budget by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hWiden hB₀
  refine ⟨?_,?_,?_,?_⟩
  · intro t i hi
    rw [hRef]
    exact hWide t i hi
  · intro t i hi
    obtain ⟨hiFlat,hiWide⟩ := hNear i hi
    rw [show flatParticleGrid (-(center.val:ℝ)*mesh) mesh i =
      (((i:ℝ)-(center:ℝ))/(n:ℝ))/ρ from flatParticleGrid_fixedOrigin_eq center i ρ]
    exact ((abs_sub_le _ (Γ t i-Γ t center) _).trans
      ((add_le_add (hWide t i hiWide) (hFlat t i hiFlat)).trans_eq (add_comm _ _))).trans
        (hBudget.trans hError)
  · intro t i hi
    rw [hRef]
    exact (hWide t i hi).trans (hWideBudget.trans hOut)
  · intro t i j hi hj
    rw [hRef,hRef,show Γ t i-Γ t center-(Γ t j-Γ t center) = Γ t i-Γ t j by ring]
    obtain ⟨hUpper,hLower⟩ := hSpacing t i j hi hj
    constructor
    · unfold outerMesh
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (mul_pos hN hCap)).2 (by simpa only [mul_comm] using hLower)
    · refine hUpper.trans_eq ?_
      rw [one_div,div_eq_mul_inv,mul_inv_rev]

end LevyProbe
