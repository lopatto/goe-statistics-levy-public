module

public import Gaussian.TruncatedCauchyFiniteSmoothing
public import Gaussian.TruncatedCauchyTimeTail

/-! Far spatial and time derivative bounds for weighted cutoff smoothing. -/

@[expose] public section

noncomputable section

open scoped NNReal BigOperators Nat

namespace LevyProbe

private theorem abs_sum_weighted_sdiff_le {ι : Type*} [DecidableEq ι] {sites nearby : Finset ι}
    (hSubset : nearby ⊆ sites) (weights values : ι → ℝ) {A B : ℝ}
    (hNearby : ∀ j ∈ nearby, |values j| ≤ A) (hOther : ∀ j ∈ sites \ nearby, |values j| ≤ B) :
    |∑ j ∈ sites, weights j * values j| ≤
      A * (∑ j ∈ nearby, |weights j|) + B * (∑ j ∈ sites \ nearby, |weights j|) := by
  have hSum (s : Finset ι) (M : ℝ) (hM : ∀ j ∈ s, |values j| ≤ M) :
      |∑ j ∈ s, weights j*values j| ≤ M * (∑ j ∈ s, |weights j|) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM j hj) (abs_nonneg _)
  rw [← Finset.sum_sdiff hSubset]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm]
  exact add_le_add (hSum nearby A hNearby) (hSum (sites \ nearby) B hOther)

private theorem inv_time_pow_le_rpow {N t D : ℝ} (hN : 0 < N) (ht : N^(-D) ≤ t) (k : ℕ) :
    (t⁻¹)^k ≤ N^(D*(k : ℝ)) := by
  have hBase := Real.rpow_pos_of_pos hN (-D)
  rw [inv_pow]
  calc
    _ ≤ ((N^(-D))^k)⁻¹ := (inv_le_inv₀ (pow_pos (hBase.trans_le ht) _) (pow_pos hBase _)).mpr
      (pow_le_pow_left₀ hBase.le ht _)
    _ = _ := by rw [← Real.rpow_mul_natCast hN.le, neg_mul, Real.rpow_neg hN.le, inv_inv]

private theorem exists_spatial_uniform_small_time {density : ℝ≥0} (hDensity : 0 < density) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (time cutoff : ℝ≥0) (x : ℝ), 0 < time → time ≤ cutoff →
      |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x| ≤
        B * ((time : ℝ)⁻¹)^(k+1) := by
  let a := Real.pi*(density : ℝ)
  let B := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*(k.factorial : ℝ)*
    (Real.pi⁻¹*(a⁻¹)^(k+1))
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro time cutoff x ht hTimeCutoff
  let γ := a*(time : ℝ)
  let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
  have hCutoff : 0 < cutoff := ht.trans_le hTimeCutoff
  have hη : 0 < (cutoff : ℝ) := hCutoff
  have htη : (time : ℝ) ≤ (cutoff : ℝ) := hTimeCutoff
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hu : u ≤ 2*(density : ℝ) := calc
    _ = (2*(density : ℝ))*((time : ℝ)/(cutoff : ℝ)) := by dsimp only [u]; ring
    _ ≤ (2*(density : ℝ))*1 := mul_le_mul_of_nonneg_left ((div_le_one hη).mpr htη) (by positivity)
    _ = _ := mul_one _
  calc
    _ ≤ 3*Real.exp (u*(Real.pi+1))*((k.factorial : ℝ)/γ^k)*(Real.pi⁻¹*γ⁻¹) :=
      abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform ht hDensity hCutoff k x
    _ ≤ 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*((k.factorial : ℝ)/γ^k)*(Real.pi⁻¹*γ⁻¹) := by
      gcongr
    _ = _ := by
      dsimp only [γ, B]
      simp only [div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow, pow_succ]
      ring

/-- `universalityperturbation2`: when the evaluation point is separated from
the selected nearby source sites, the cutoff smoothing's fixed-order spatial
derivative is controlled by an arbitrarily small power times their mass,
and a polynomial times the mass of all other source sites. This is the
spatial bound used in LSY v4 (3.119). -/
theorem exists_abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_power_tail
    {ι : Type*} [DecidableEq ι] {density : ℝ≥0} (hDensity : 0 < density) {ε : ℝ} (hε : 0 < ε)
    (D₁ D₂ : ℝ) (k : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (sites nearby : Finset ι) (centers weights : ι → ℝ) (N : ℝ) (time cutoff : ℝ≥0) (x : ℝ),
        nearby ⊆ sites → 1 ≤ N → N^(-D₁) ≤ (time : ℝ) → time ≤ cutoff → cutoff ≤ 1 →
        (∀ j ∈ nearby, N^ε*(cutoff : ℝ) ≤ |x-centers j|) →
        |iteratedDeriv k (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) x| ≤
          (A*N^(-D₂))*(∑ j ∈ nearby, |weights j|) +
            (B*N^(D₁*((k+1 : ℕ) : ℝ)))*(∑ j ∈ sites \ nearby, |weights j|) := by
  obtain ⟨A, hA, hTail⟩ := exists_abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_power_tail
    hDensity hε D₁ D₂ k
  obtain ⟨B, hB, hUniform⟩ := exists_spatial_uniform_small_time hDensity k
  refine ⟨A, B, hA, hB, ?_⟩
  intro sites nearby centers weights N time cutoff x hSubset hN hTimeLe hTimeCutoff hCutoffLe hSeparation
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have ht : 0 < time := (Real.rpow_pos_of_pos hN' _).trans_le hTimeLe
  have hCutoff : 0 < cutoff := ht.trans_le hTimeCutoff
  rw [iteratedDeriv_truncatedCauchyFiniteSmoothing sites centers weights ht hDensity hCutoff]
  refine abs_sum_weighted_sdiff_le hSubset weights _ ?_ ?_
  · intro j hj
    exact hTail N time cutoff (x-centers j) hN hTimeLe hTimeCutoff hCutoffLe (hSeparation j hj)
  · intro j _
    exact (hUniform time cutoff (x-centers j) ht hTimeCutoff).trans
      (mul_le_mul_of_nonneg_left (inv_time_pow_le_rpow hN' hTimeLe (k+1)) hB.le)

private theorem exists_time_uniform_small_time {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ B : ℝ, 0 < B ∧ ∀ (time cutoff : ℝ≥0) (x : ℝ), 0 < time → time ≤ cutoff →
      |deriv (fun t : ℝ => truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff x) time| ≤
        B*((time : ℝ)⁻¹)^2 := by
  let a := Real.pi*(density : ℝ)
  let C := truncatedCauchyTimeDerivativeConstant density
  let B := C*(a⁻¹)^2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hC : 0 < C := by
    dsimp only [C, truncatedCauchyTimeDerivativeConstant]
    positivity
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro time cutoff x ht hTimeCutoff
  have h := abs_deriv_time_truncatedCauchyLebesgueDensity_le_of_le_cutoff ht hDensity hTimeCutoff x
  calc
    _ ≤ C/(x^2+(a*(time : ℝ))^2) := h
    _ ≤ C/(a*(time : ℝ))^2 :=
      div_le_div_of_nonneg_left hC.le (by positivity) (le_add_of_nonneg_left (sq_nonneg x))
    _ = _ := by dsimp only [B]; simp only [div_eq_mul_inv, mul_inv, ← inv_pow, mul_pow]; ring

/-- `universalityperturbation2`: the far time derivative of finite cutoff
smoothing has the same nearby-source and remaining-source split as the spatial
derivatives. One extra cutoff in the separation controls the generator's
spatial evaluation interval. -/
theorem exists_abs_deriv_time_truncatedCauchyFiniteSmoothing_le_power_tail
    {ι : Type*} [DecidableEq ι] {density : ℝ≥0} (hDensity : 0 < density) {ε : ℝ} (hε : 0 < ε)
    (D₁ D₂ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (sites nearby : Finset ι) (centers weights : ι → ℝ) (N : ℝ) (time cutoff : ℝ≥0) (x : ℝ),
        nearby ⊆ sites → 1 ≤ N → N^(-D₁) ≤ (time : ℝ) → time ≤ cutoff → cutoff ≤ 1 →
        (∀ j ∈ nearby, (1+N^ε)*(cutoff : ℝ) ≤ |x-centers j|) →
        |deriv (fun t : ℝ => truncatedCauchyFiniteSmoothing sites centers weights
          (Real.toNNReal t) density cutoff x) time| ≤
          (A*N^(-D₂))*(∑ j ∈ nearby, |weights j|) +
            (B*N^(D₁*2))*(∑ j ∈ sites \ nearby, |weights j|) := by
  obtain ⟨A, hA, hTail⟩ := exists_abs_deriv_time_truncatedCauchyLebesgueDensity_le_power_tail hDensity hε D₁ D₂
  obtain ⟨B, hB, hUniform⟩ := exists_time_uniform_small_time hDensity
  refine ⟨A, B, hA, hB, ?_⟩
  intro sites nearby centers weights N time cutoff x hSubset hN hTimeLe hTimeCutoff hCutoffLe hSeparation
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have ht' : 0 < (time : ℝ) := (Real.rpow_pos_of_pos hN' _).trans_le hTimeLe
  have ht : 0 < time := ht'
  have hCutoff : 0 < cutoff := ht.trans_le hTimeCutoff
  have hDeriv := hasDerivAt_time_truncatedCauchyFiniteSmoothing sites centers weights ht' hDensity hCutoff x
  rw [hDeriv.deriv, Real.toNNReal_coe]
  refine abs_sum_weighted_sdiff_le hSubset weights _ ?_ ?_
  · intro j hj
    have h := hTail N time cutoff (x-centers j) hN hTimeLe hTimeCutoff hCutoffLe (hSeparation j hj)
    have hExact := hasDerivAt_truncatedCauchyLebesgueDensity ht' hDensity hCutoff (x-centers j)
    rwa [hExact.deriv, Real.toNNReal_coe] at h
  · intro j _
    have h := hUniform time cutoff (x-centers j) ht hTimeCutoff
    have hExact := hasDerivAt_truncatedCauchyLebesgueDensity ht' hDensity hCutoff (x-centers j)
    rw [hExact.deriv, Real.toNNReal_coe] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using
      (inv_time_pow_le_rpow hN' hTimeLe 2)) hB.le)

end LevyProbe
