module

public import Gaussian.WeakDiagonalCorridor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic polynomial and logarithmic scales for the weak Gaussian mesh. -/

@[expose] public section

noncomputable section

open Filter
open scoped Real Topology

namespace LevyProbe

private theorem tendsto_logPow_div_nat_rpow (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Real.log n)^p/(n : ℝ)^a) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (p : ℝ) ha).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simpa only [Function.comp_def,Real.rpow_natCast] using h

/-- The height floor retains polynomially many wavelengths and every Schur
threshold is a vanishing multiple of its characteristic height. -/
theorem eventually_weakDiagonal_mesh_budgets {δ H ρ A b C : ℝ} (hδ : 0 < δ)
    (hδ₄ : δ < 1/4) (hH : 0 < H) (hρ : 0 < ρ) (hA : 0 < A)
    (hb : 0 < b) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let floor := (n : ℝ)^(4*δ-1)
      let L := Real.log n
      let C₀ := 10+200000*Real.sqrt (3/H)
      let B₀ := C₀*L^2*(H+H^2/2)/Real.sqrt ((n : ℝ)*H)
      let ξ := fun η => C*L^2/Real.sqrt ((n : ℝ)*η)
      0 < floor ∧ floor ≤ H ∧ 1 ≤ L ∧
      B₀ ≤ H/4 ∧ 8*B₀/H^2 ≤ ρ ∧ 2*(n : ℝ)^(-3 : ℝ) ≤ ρ/2 ∧
      ∀ η, floor ≤ η → 1 ≤ (n : ℝ)*η ∧ ξ η ≤ 1/4 ∧ (8*A/b)*ξ η ≤ ρ/2 := by
  let C₀ := 10+200000*Real.sqrt (3/H)
  let K := (C₀*(H+H^2/2))/Real.sqrt H
  have hK : 0 < K := by unfold K C₀; positivity
  have hA' : 0 < 8*A/b := by positivity
  have hSeedScale : Tendsto (fun n : ℕ => K*((Real.log n)^2/(n : ℝ)^(1/2 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_logPow_div_nat_rpow 2 (by norm_num : 0 < (1/2 : ℝ))).const_mul K
  have hRateScale : Tendsto (fun n : ℕ => C*((Real.log n)^2/(n : ℝ)^(2*δ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_logPow_div_nat_rpow 2 (show 0 < 2*δ by positivity)).const_mul C
  have hFloorScale : Tendsto (fun n : ℕ => (n : ℝ)^(4*δ-1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith only [hδ₄] : 0 < 1-4*δ)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).congr
      (fun n => by simp only [Function.comp_apply]; congr 1; ring)
  have hMeshScale : Tendsto (fun n : ℕ => 2*(n : ℝ)^(-3 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (3 : ℝ))).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul 2
  have hSeedBudget : 0 < min (H/4) (ρ*H^2/8) := lt_min (by positivity) (by positivity)
  have hRateBudget : 0 < min (1/4) (ρ/2/(8*A/b)) := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ),
    hFloorScale.eventually (Iio_mem_nhds hH),hMeshScale.eventually (Iio_mem_nhds (half_pos hρ)),
    hSeedScale.eventually (Iio_mem_nhds hSeedBudget),hRateScale.eventually (Iio_mem_nhds hRateBudget)]
    with n hn hL hFloor hMesh hSeed hRate
  intro floor L C₀' B₀ ξ
  have hN : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hN₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have hB : B₀ = K*((Real.log n)^2/(n : ℝ)^(1/2 : ℝ)) := by
    unfold B₀ C₀' K C₀ L
    rw [Real.sqrt_mul hN₀.le,Real.sqrt_eq_rpow (n : ℝ)]
    ring
  rw [← hB] at hSeed
  have hSeed₁ : B₀ ≤ H/4 := hSeed.le.trans (min_le_left _ _)
  have hSeed₂ : 8*B₀/H^2 ≤ ρ := by
    apply (div_le_iff₀ (by positivity : 0 < H^2)).2
    have h := hSeed.le.trans (min_le_right (H/4) (ρ*H^2/8))
    linarith only [h]
  refine ⟨Real.rpow_pos_of_pos hN₀ _,hFloor.le,hL,hSeed₁,hSeed₂,hMesh.le,?_⟩
  intro η hη
  have hEq : (n : ℝ)*floor = (n : ℝ)^(4*δ) := by
    calc
      _ = (n : ℝ)^(1 : ℝ)*(n : ℝ)^(4*δ-1) := by simp [floor]
      _ = _ := by rw [← Real.rpow_add hN₀]; congr 1; ring
  have hnη : (n : ℝ)^(4*δ) ≤ (n : ℝ)*η := hEq ▸ mul_le_mul_of_nonneg_left hη hN₀.le
  have h₁ : 1 ≤ (n : ℝ)*η := (Real.one_le_rpow hN (by positivity)).trans hnη
  have hSqrt : (n : ℝ)^(2*δ) ≤ Real.sqrt ((n : ℝ)*η) := by
    have he : Real.sqrt ((n : ℝ)^(4*δ)) = (n : ℝ)^(2*δ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le]
      congr 1
      ring
    rw [← he]
    exact Real.sqrt_le_sqrt hnη
  have hξ : ξ η ≤ C*((Real.log n)^2/(n : ℝ)^(2*δ)) := by
    unfold ξ L
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN₀ _) hSqrt
  refine ⟨h₁,hξ.trans (hRate.le.trans (min_le_left _ _)),?_⟩
  have h := hξ.trans (hRate.le.trans (min_le_right (1/4) (ρ/2/(8*A/b))))
  rw [mul_comm]
  exact (le_div_iff₀ hA').mp h

/-- Uniform seed budgets for a varying native high point bounded below by a fixed height. -/
theorem eventually_weakDiagonal_native_seed_budgets {H₁ ρ : ℝ} (hH₁ : 0 < H₁) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ H ∈ Set.Icc H₁ (1 : ℝ),
      let L := Real.log n
      let B := (10+200000*Real.sqrt (3/H))*L^2*(H+H^2/2)/Real.sqrt ((n : ℝ)*H)
      B ≤ H/4 ∧ 8*B/H^2 ≤ ρ := by
  let C := 10+200000*Real.sqrt (3/H₁)
  let K := C*(3/2)/Real.sqrt H₁
  have hT : Tendsto (fun n : ℕ => K*((Real.log n)^2/(n : ℝ)^(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_logPow_div_nat_rpow 2 (by norm_num : 0 < (1/2 : ℝ))).const_mul K
  have hMin : 0 < min (H₁/4) (ρ*H₁^2/8) := lt_min (by positivity) (by positivity)
  filter_upwards [hT.eventually (Iio_mem_nhds hMin),eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  intro H hH L B
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn₁)
  have hHp := hH₁.trans_le hH.1
  have hC : 10+200000*Real.sqrt (3/H) ≤ C := by
    have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (3 : ℝ)) hH₁ hH.1)
    unfold C
    linarith only [h]
  have hH₂ : H^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hHp.le hH.2 2
  have hH' : H+H^2/2 ≤ 3/2 := by linarith only [hH.2,hH₂]
  have hB : B ≤ K*((Real.log n)^2/(n : ℝ)^(1/2 : ℝ)) := by
    unfold B K L
    have hD : Real.sqrt ((n : ℝ)*H₁) ≤ Real.sqrt ((n : ℝ)*H) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH.1 hN.le)
    calc
      _ ≤ C*(Real.log n)^2*(3/2)/Real.sqrt ((n : ℝ)*H) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hH'
          (by positivity) (by unfold C; positivity)
      _ ≤ C*(Real.log n)^2*(3/2)/Real.sqrt ((n : ℝ)*H₁) :=
        div_le_div_of_nonneg_left (by unfold C; positivity)
          (Real.sqrt_pos.2 (mul_pos hN hH₁)) hD
      _ = _ := by
        rw [Real.sqrt_mul hN.le,Real.sqrt_eq_rpow (n : ℝ)]
        ring
  have h₁ : B ≤ H₁/4 := hB.trans (hn.le.trans (min_le_left _ _))
  have h₂ : B ≤ ρ*H₁^2/8 := hB.trans (hn.le.trans (min_le_right _ _))
  refine ⟨h₁.trans (by linarith only [hH.1]),?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hHp)).2
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH₁.le hH.1 2) hρ.le
  linarith only [h₂,h]

/-- A power of the dimension dominates the sum of the diagonal and signed
off-diagonal error coefficients uniformly above the native floor. -/
theorem eventually_isotropicGaussian_grid_rate {δ c D : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, (n : ℝ)^(4*δ-1) ≤ η →
      let L := Real.log n
      let K := Real.sqrt (256*L^2/c/((n : ℝ)*η))
      let e := D*L^2/Real.sqrt ((n : ℝ)*η)
      0 ≤ e ∧ e ≤ 1 ∧ K ≤ 1 ∧
      e+200000*L^2*K ≤ (n : ℝ)^(2*δ)/(8*Real.sqrt ((n : ℝ)*η)) := by
  let C := D+3200000/Real.sqrt c
  have hC : 0 ≤ C := by unfold C; positivity
  have hT : Tendsto (fun n : ℕ => C*((Real.log n)^3/(n : ℝ)^(2*δ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_logPow_div_nat_rpow 3 (show 0 < 2*δ by positivity)).const_mul C
  filter_upwards [hT.eventually (Iio_mem_nhds (by norm_num : 0 < (1/8 : ℝ))),
    eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)]
    with n hRate hn hL
  intro η hη L K e
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hη₀ : 0 < η := (Real.rpow_pos_of_pos hN _).trans_le hη
  let p := Real.sqrt ((n : ℝ)*η)
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos hN hη₀)
  have hL₁ : 1 ≤ L := hL
  have hEq : (n : ℝ)*(n : ℝ)^(4*δ-1) = (n : ℝ)^(4*δ) := by
    calc
      _ = (n : ℝ)^(1 : ℝ)*(n : ℝ)^(4*δ-1) := by simp
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have hnη : (n : ℝ)^(4*δ) ≤ (n : ℝ)*η := hEq ▸ mul_le_mul_of_nonneg_left hη hN.le
  have hSqrt : (n : ℝ)^(2*δ) ≤ p := by
    have he : Real.sqrt ((n : ℝ)^(4*δ)) = (n : ℝ)^(2*δ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      congr 1
      ring
    rw [← he]
    exact Real.sqrt_le_sqrt hnη
  have hK : K = (16*L/Real.sqrt c)/p := by
    unfold K p
    rw [Real.sqrt_div' _ (by positivity : 0 ≤ (n : ℝ)*η),Real.sqrt_div' _ hc.le,
      Real.sqrt_mul (by norm_num : 0 ≤ (256 : ℝ)),Real.sqrt_sq (zero_le_one.trans hL₁)]
    rw [show Real.sqrt 256 = 16 from Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2 (by norm_num)]
  have he : 0 ≤ e := by unfold e; positivity
  have hL₂ : L^2 ≤ L^3 := by
    rw [pow_succ]
    exact (le_mul_iff_one_le_right (sq_pos_of_pos (zero_lt_one.trans_le hL₁))).2 hL₁
  have hUpper : e+200000*L^2*K ≤ C*L^3/p := by
    unfold e
    rw [hK]
    calc
      _ ≤ D*L^3/p+200000*L^2*(16*L/Real.sqrt c/p) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂ hD) hp.le) le_rfl
      _ = _ := by unfold C; ring
  have hRate' : C*L^3 ≤ (n : ℝ)^(2*δ)/8 := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hN (2*δ))).1
      (show C*L^3/(n : ℝ)^(2*δ) ≤ 1/8 from by
        rw [mul_div_assoc]
        exact hRate.le)
    exact h.trans_eq (by ring)
  have hFinal : e+200000*L^2*K ≤ (n : ℝ)^(2*δ)/(8*p) := by
    refine hUpper.trans ?_
    calc
      _ ≤ ((n : ℝ)^(2*δ)/8)/p := div_le_div_of_nonneg_right hRate' hp.le
      _ = _ := by ring
  have hSmall : e+200000*L^2*K ≤ 1/8 := by
    refine hFinal.trans ((div_le_iff₀ (by positivity : 0 < 8*p)).2 ?_)
    exact hSqrt.trans_eq (by ring)
  have hK₀ : 0 ≤ K := Real.sqrt_nonneg _
  have hCoeff : 1 ≤ 200000*L^2 := by
    have hp := one_le_pow₀ hL₁ (n := 2)
    linarith only [hp]
  have hKSmall : K ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hCoeff hK₀
    linarith only [h,hSmall,he]
  exact ⟨he,(by nlinarith only [hSmall,mul_nonneg (by positivity : 0 ≤ 200000*L^2) hK₀]),
    hKSmall,hFinal⟩

end LevyProbe
