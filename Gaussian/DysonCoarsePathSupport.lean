module

public import Gaussian.DysonBrownianCellMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial support of every common-signal Dyson path on the full unit interval. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u v

namespace LevyProbe

/-- One Brownian cell controls coarse uniform displacement from the whole
initial spectrum with any inverse-polynomial failure probability. -/
theorem eventually_measureReal_dyson_compactInterval_displacement_bad_le (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} {A : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ : ℝ} {T : ℝ≥0} (_hT : 0 < T) (_hT₁ : T ≤ 1) (_hR : (T:ℝ) ≤ R)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω)),
    P.real {ω | ∃ α : A, ∃ t ∈ Icc (0 : ℝ) (T:ℝ), ∃ i : Fin n,
      8*(n : ℝ)^3 < |x α ω t i-x α ω 0 i|} ≤ (n : ℝ)^(-D) := by
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D+1) (1/2) (by norm_num)).const_mul 2).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simp only [mul_zero] at hLim
  filter_upwards [eventually_ge_atTop (1 : ℕ),hLim.eventually_lt_const zero_lt_one] with n hn hTail
  intro Ω A _ P W hW x R σ T hT hT₁ hR hσ hσ₁ hGraph
  let _ : IsProbabilityMeasure P := (hW ⟨0,hn⟩).isGaussianProcess.isProbabilityMeasure
  let N : ℝ := n
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hCont : ∀ᵐ ω ∂P, ContinuousOn (fun (t : ℝ) (i : Fin n) => σ*W i t.toNNReal ω) (Icc (0 : ℝ) R) := by
    filter_upwards [ae_all_iff.2 fun i => (hW i).cont] with ω hω
    exact (continuous_pi fun i => continuous_const.mul ((hω i).comp continuous_real_toNNReal)).continuousOn
  have hB := measureReal_dyson_brownian_cell_bad_le hn hW hσ hGraph hCont (0 : ℝ≥0)
    (T := T) hT (by simpa only [NNReal.coe_zero,zero_add]) hN
  simp only [NNReal.coe_zero,zero_add,sub_zero] at hB
  have hTreal : (T:ℝ) ≤ 1 := by exact_mod_cast hT₁
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast hT
  have hMove : Real.sqrt (4*N^3*(σ*N)^2+N)+(2*N+1)*(σ*N) ≤ 8*N^3 := by
    have hA : σ*N ≤ N := mul_le_of_le_one_left hN.le hσ₁
    have hA₀ : 0 ≤ σ*N := mul_nonneg hσ hN.le
    have hS : 4*N^3*(σ*N)^2+N ≤ 4*N^5+N := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA 2) (by positivity : 0 ≤ 4*N^3)
      nlinarith only [h]
    have hPow : N^5 ≤ N^6 := pow_le_pow_right₀ hN₁ (by decide)
    have hN6 : N ≤ N^6 := by simpa only [pow_one] using pow_le_pow_right₀ hN₁ (show 1 ≤ 6 by decide)
    have hSqrt : Real.sqrt (4*N^3*(σ*N)^2+N) ≤ 3*N^3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith only [hS,hPow,hN6,show 0 ≤ N^6 by positivity]⟩
    have hP : N^2 ≤ N^3 := pow_le_pow_right₀ hN₁ (by decide)
    have hN3 : N ≤ N^3 := by simpa only [pow_one] using pow_le_pow_right₀ hN₁ (show 1 ≤ 3 by decide)
    have hD := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2*N+1)
    linarith only [hSqrt,show (2*N+1)*(σ*N) ≤ 3*N^3 by nlinarith only [hD,hP,hN3],
      show 0 ≤ N^3 by positivity]
  refine ((measureReal_mono ?_).trans hB).trans ?_
  · rintro ω ⟨a,t,ht,i,hi⟩
    have hNorm : Real.sqrt (4*N^3*(σ*N)^2+N*(T:ℝ)) ≤ Real.sqrt (4*N^3*(σ*N)^2+N) :=
      Real.sqrt_le_sqrt (add_le_add_right (mul_le_of_le_one_right hN.le hTreal) _)
    exact ⟨a,t,ht,i,((add_le_add_left hNorm _).trans hMove).trans_lt hi⟩
  · have hE : Real.exp (-(N^2/(2*(T:ℝ)))) ≤ Real.exp (-(1/2)*N) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      apply (neg_le_neg_iff).2
      apply (le_div_iff₀ (mul_pos zero_lt_two hTpos)).2
      have h := mul_le_of_le_one_left hN.le hTreal
      nlinarith only [h,mul_le_mul_of_nonneg_right hN₁ hN.le]
    have hL : 2*N^(D+1)*Real.exp (-(1/2)*N) ≤ 1 := by
      simpa only [Function.comp_apply,mul_assoc] using hTail.le
    have hRpow : 2*N*Real.exp (-(1/2)*N) = N^(-D)*(2*N^(D+1)*Real.exp (-(1/2)*N)) := by
      rw [show N^(-D)*(2*N^(D+1)*Real.exp (-(1/2)*N)) =
        2*(N^(-D)*N^(D+1))*Real.exp (-(1/2)*N) by ring,← Real.rpow_add hN,
        show -D+(D+1)=1 by ring,Real.rpow_one]
    calc
      _ ≤ N*(2*Real.exp (-(1/2)*N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) hN.le
      _ = N^(-D)*(2*N^(D+1)*Real.exp (-(1/2)*N)) := by rw [← hRpow]; ring
      _ ≤ N^(-D) := mul_le_of_le_one_right (by positivity) hL

/-- One Brownian cell controls coarse uniform displacement from the whole
initial spectrum with any inverse-polynomial failure probability. -/
theorem eventually_measureReal_dyson_unitInterval_displacement_bad_le (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} {A : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ : ℝ} (hR : 1 ≤ R)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω)),
    P.real {ω | ∃ α : A, ∃ t ∈ Icc (0 : ℝ) 1, ∃ i : Fin n,
      8*(n : ℝ)^3 < |x α ω t i-x α ω 0 i|} ≤ (n : ℝ)^(-D) := by
  filter_upwards [eventually_measureReal_dyson_compactInterval_displacement_bad_le D] with n hN
  intro Ω A _ P W hW x R σ hR hσ hσ₁ hGraph
  simpa only [NNReal.coe_one] using hN hW (T:=1) zero_lt_one le_rfl
    (by simpa only [NNReal.coe_one] using hR) hσ hσ₁ hGraph

end LevyProbe
