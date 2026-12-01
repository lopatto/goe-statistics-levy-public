module

public import Gaussian.TruncatedCauchyScaling
public import Gaussian.DysonPaddedChartGeometry

/-! The padded row samples and physical shift scales agree on the retained grid. -/

@[expose] public section

noncomputable section

open scoped NNReal

namespace LevyProbe

/-- The microscopic mesh shrinks by precisely the energy compression factor. -/
theorem dysonPadded_inv_unfolded_mesh_eq (n : ℕ) (ρ : ℝ) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    (M*ρ)⁻¹ = dysonPaddedEnergyScale n*(N*ρ)⁻¹ := by
  intro N M
  let a := dysonPaddedEnergyScale n
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hDim : M*a = N := mul_dysonPaddedEnergyScale n
  have h : N*ρ = a*(M*ρ) := by rw [← hDim]; ring
  change (M*ρ)⁻¹ = a*(N*ρ)⁻¹
  rw [h]
  calc
    _ = (a*a⁻¹)*(M*ρ)⁻¹ := by rw [mul_inv_cancel₀ ha.ne',one_mul]
    _ = _ := by simp only [mul_inv]; ring

/-- The retained rank differences are unchanged by the common padded placement. -/
theorem dysonPaddedRank_real_sub_eq {n : ℕ} (center i j : Fin (n+1)) :
    (dysonPaddedRank center i:ℝ)-(dysonPaddedRank center j:ℝ) = (i:ℝ)-(j:ℝ) := by
  have hi := dysonPaddedRank_real_sub center i
  have hj := dysonPaddedRank_real_sub center j
  linarith only [hi,hj]

/-- The row-convolution coefficient survives padding exactly when the
physical time, cutoff, and mesh are expressed in the same units. -/
theorem dysonPadded_cauchyMesh_sample_eq_native {n : ℕ}
    (center i j : Fin (n+1)) {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    let aNN : ℝ≥0 := ⟨a,(dysonPaddedEnergyScale_pos n).le⟩
    let mesh := (N*(density:ℝ))⁻¹
    let mesh' := (M*(density:ℝ))⁻¹
    mesh'*truncatedCauchyLebesgueDensity (aNN*time) density (aNN*cutoff)
      (mesh'*((dysonPaddedRank center i:ℝ)-(dysonPaddedRank center j:ℝ))) =
    mesh*truncatedCauchyLebesgueDensity time density cutoff (mesh*((i:ℝ)-(j:ℝ))) := by
  intro N M a aNN mesh mesh'
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have haNN : 0 < aNN := ha
  have hMesh : mesh' = a*mesh := dysonPadded_inv_unfolded_mesh_eq n density
  have hRank := dysonPaddedRank_real_sub_eq center i j
  let x := mesh*((i:ℝ)-(j:ℝ))
  have hX : mesh'*((dysonPaddedRank center i:ℝ)-(dysonPaddedRank center j:ℝ)) = a*x := by
    rw [hMesh,hRank,mul_assoc]
  have hP : truncatedCauchyLebesgueDensity (aNN*time) density (aNN*cutoff) (a*x) =
      a⁻¹*truncatedCauchyLebesgueDensity time density cutoff x :=
    truncatedCauchyLebesgueDensity_mul_space_time_cutoff haNN ht hρ hc x
  change mesh'*truncatedCauchyLebesgueDensity (aNN*time) density (aNN*cutoff)
    (mesh'*((dysonPaddedRank center i:ℝ)-(dysonPaddedRank center j:ℝ))) =
    mesh*truncatedCauchyLebesgueDensity time density cutoff x
  rw [hX,hP,hMesh]
  calc
    _ = (a*a⁻¹)*(mesh*truncatedCauchyLebesgueDensity time density cutoff x) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha.ne',one_mul]

/-- A fixed mesoscopic power on the normalized clock has a uniformly
comparable radius on the original clock, with the exact factor retained. -/
theorem dysonPadded_native_shiftRadius_bounds (n : ℕ) {h σ ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hClock : dysonPaddedEnergyScale n*h = σ) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let R := σ*M^ε/dysonPaddedEnergyScale n
    R = h*M^ε ∧ h*N^ε ≤ R ∧ R ≤ 2^ε*(h*N^ε) := by
  intro N M R
  have hN : 0 < N := by unfold N; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hMN : M ≤ 2*N := by unfold N M; push_cast; linarith only
  have ha := dysonPaddedEnergyScale_pos n
  have hEq : R = h*M^ε := by
    unfold R
    rw [← hClock]
    apply (div_eq_iff ha.ne').2
    ring
  refine ⟨hEq,?_,?_⟩
  · rw [hEq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hNM hε) hh.le
  · rw [hEq]
    calc
      _ ≤ h*(2*N)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hN.le.trans hNM) hMN hε) hh.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le]; ring

/-- The exact padded nominal clock corresponds to a bounded, explicit
prefactor in the original variance-time power. -/
theorem dysonPadded_native_nominal_elapsed_bounds (n : ℕ) {h ω₁ : ℝ} (hω₁ : 0 ≤ ω₁)
    (hClock : dysonPaddedEnergyScale n*h = ((2*n+1:ℕ):ℝ)^(ω₁-1)) :
    let N := ((n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    h = (a⁻¹)^ω₁*N^(ω₁-1) ∧ N^(ω₁-1) ≤ h ∧ h ≤ 2^ω₁*N^(ω₁-1) := by
  intro N a
  let M := ((2*n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hIa : 0 < a⁻¹ := inv_pos.mpr ha
  have hDim : M*a = N := mul_dysonPaddedEnergyScale n
  have hClock' : a*h = M^(ω₁-1) := hClock
  have hM : M = N*a⁻¹ := by rw [← hDim,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  have hEq : h = (a⁻¹)^ω₁*N^(ω₁-1) := by
    calc
      _ = M^(ω₁-1)*a⁻¹ := by
        rw [← hClock',show a*h*a⁻¹=(a*a⁻¹)*h by ring,mul_inv_cancel₀ ha.ne',one_mul]
      _ = (N*a⁻¹)^(ω₁-1)*a⁻¹ := by rw [hM]
      _ = N^(ω₁-1)*((a⁻¹)^(ω₁-1)*a⁻¹) := by rw [Real.mul_rpow hN.le hIa.le,mul_assoc]
      _ = _ := by
        nth_rw 2 [← Real.rpow_one a⁻¹]
        rw [← Real.rpow_add hIa,sub_add_cancel,mul_comm]
  have hL : 1 ≤ a⁻¹ := by
    have hInv := inv_anti₀ ha (dysonPaddedEnergyScale_bounds n).2
    simpa only [inv_one] using hInv
  have hU : a⁻¹ ≤ 2 := by
    have hInv := inv_anti₀ (by norm_num : (0:ℝ)<1/2) (dysonPaddedEnergyScale_bounds n).1
    norm_num at hInv
    exact hInv
  refine ⟨hEq,?_,?_⟩
  · calc
      _ = 1*N^(ω₁-1) := (one_mul _).symm
      _ ≤ (a⁻¹)^ω₁*N^(ω₁-1) :=
        mul_le_mul_of_nonneg_right (Real.one_le_rpow hL hω₁) (Real.rpow_nonneg hN.le _)
      _ = _ := hEq.symm
  · rw [hEq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hIa.le hU hω₁) (Real.rpow_nonneg hN.le _)

end LevyProbe
