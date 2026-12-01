module

public import Gaussian.InterpolationTraceMeshPowers
public import Comparison.UniformGrid

/-! The explicit left-time and label grids give one mixed trace event on the full rectangle. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The finite polynomial grids preserve the original local-law threshold
throughout time and interpolation parameter, including the endpoints. -/
theorem measureReal_interpolationTrace_uniformGrid_bad_le
    {n k : ℕ} (hn : 4 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ℝ → ℝ → Fin n → ℝ} {m : Ω → ℝ → ℝ → ℂ → ℂ}
    {J J' : ℝ → Set ℝ} {I : Set ℝ} {T D W ε : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hε : 0 ≤ ε)
    (hI : ∀ η ∈ I, (n : ℝ)⁻¹ ≤ η)
    (hD : D*((n : ℝ)^k)⁻¹ ≤ ((n : ℝ)^3)⁻¹)
    (hWindow : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |a-b| ≤ ((n : ℝ)^k)⁻¹ → J a ⊆ J' b)
    (good : Set Ω) {εStart εT εNode : ℝ} (hStart : P.real goodᶜ ≤ εStart) :
    let τ := ((n : ℝ)^16)⁻¹
    let Δ := ((n : ℝ)^k)⁻¹
    let S := fun j : Fin (n^16+1) => intervalGridPoint 0 T (n^16) j
    (P.real {ω | ∃ j : Fin (n^16+1), ∃ α ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (S j) (S j+τ),
      ∃ i : Fin n, ((n : ℝ)^3)⁻¹ < |x ω α t i-x ω α (S j) i|} ≤ εT) →
    (∀ ω ∈ good, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a-b| ≤ Δ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin n, |x ω b t i-x ω a t i| ≤ ((n : ℝ)^3)⁻¹) →
    (∀ ω ∈ good, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a-b| ≤ Δ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s (s+τ), ∀ E ∈ J a, ∀ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      ‖m ω b s z-m ω a t z‖ ≤ (τ/η+D*Δ)/η^2) →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) 1,
      P.real {ω | ∃ E ∈ J' b, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        W*(n : ℝ)^ε/((n : ℝ)*η) < ‖stieltjesVector (x ω b s) z-m ω b s z‖} ≤ εNode) →
    P.real {ω | ∃ α ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) T, ∃ E ∈ J α, ∃ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      (W+1)*(n : ℝ)^ε/((n : ℝ)*η) < ‖stieltjesVector (x ω α t) z-m ω α t z‖} ≤
      εStart+εT+(((n^16+1 : ℕ) : ℝ)*((n^k+1 : ℕ) : ℝ))*εNode := by
  intro τ Δ S hMotion hAffine hRef hNode
  let Q := fun j : Fin (n^k+1) => intervalGridPoint 0 1 (n^k) j
  let N : ℝ := n
  have hN₄ : 4 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₄]
  have hN₁ : 1 ≤ N := by linarith only [hN₄]
  have hNn : 0 < n := by omega
  have hM : 0 < n^16 := pow_pos hNn _
  have hk : 0 < n^k := pow_pos hNn _
  have hS (j : Fin (n^16+1)) : S j ∈ Icc (0 : ℝ) T := intervalGridPoint_mem_Icc hT hM j
  have hQ (j : Fin (n^k+1)) : Q j ∈ Icc (0 : ℝ) 1 := intervalGridPoint_mem_Icc zero_le_one hk j
  have hTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ∃ j : Fin (n^16+1), t ∈ Icc (S j) (S j+τ) := by
    obtain ⟨j,hLeft,hDist⟩ := exists_lower_intervalGridPoint ht hM
    have hStep : (T-0)/((n^16 : ℕ) : ℝ) ≤ τ := by
      unfold τ
      rw [sub_zero,Nat.cast_pow,← one_div]
      exact div_le_div_of_nonneg_right hT₁ (by positivity)
    exact ⟨j,hLeft,by have h := hDist.trans hStep; change t-S j ≤ τ at h; linarith only [h]⟩
  have hLabel (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : ∃ j : Fin (n^k+1), |a-Q j| ≤ Δ ∧ J a ⊆ J' (Q j) := by
    obtain ⟨j,h⟩ := exists_intervalGridPoint_dist_le ha hk
    have hStep : |a-Q j| ≤ Δ := by
      simpa only [Q,Δ,sub_zero,Nat.cast_pow,one_div] using h
    exact ⟨j,hStep,hWindow a ha (Q j) (hQ j) hStep⟩
  let R (η : ℝ) := W*N^ε/(N*η)
  have hPos (η : ℝ) (hη : η ∈ I) : 0 < η := (inv_pos.mpr hN).trans_le (hI η hη)
  have hP := measureReal_interpolationTraceMesh_bad_le hNn hPos
    (Ct := (N^3)⁻¹) (Ca := (N^3)⁻¹) (by positivity) (by positivity) S Q hS hTime hLabel good
    hStart hMotion
    (fun ω hω a ha j hj t ht i => hAffine ω hω a ha (Q j) (hQ j) hj t ht i)
    (fun ω hω a ha j hj _ _ v hv E hE η hη => hRef ω hω a ha (Q j) (hQ j) hj (S v) (hS v) _ hv E hE η hη)
    R (fun j l => hNode (S j) (hS j) (Q l) (hQ l))
  refine (measureReal_mono ?_).trans hP
  rintro ω ⟨a,ha,t,ht,E,hE,η,hη,hFail⟩
  have hD' : D*Δ ≤ (N^3)⁻¹ := hD
  have hMesh := interpolationTraceMesh_error_le_inv_height hN₄ (hI η hη) (τ := τ) le_rfl
    (C₀ := (N^3)⁻¹) le_rfl (C₁ := (N^3)⁻¹) le_rfl hD'
  have hPow : 1 ≤ N^ε := by rw [← Real.rpow_zero N]; exact Real.rpow_le_rpow_of_exponent_le hN₁ hε
  have hEta : 0 ≤ N*η := mul_nonneg hN.le (hPos η hη).le
  have hExtra := hMesh.trans (div_le_div_of_nonneg_right hPow hEta)
  have hBnd : R η+((N^3)⁻¹+(N^3)⁻¹+τ/η+D*Δ)/η^2 ≤ (W+1)*N^ε/(N*η) :=
    calc
      _ ≤ R η+N^ε/(N*η) := add_le_add le_rfl hExtra
      _ = _ := by unfold R; ring
  exact ⟨a,ha,t,ht,E,hE,η,hη,hBnd.trans_lt hFail⟩

end LevyProbe
