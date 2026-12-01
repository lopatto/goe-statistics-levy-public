module

public import EntryLaw.SmallAlphaCavityTails
public import Local.InversePowerExpectation

/-! The polynomial and logarithmic scales in the adjacent Section 8 moment
comparisons. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LevyProbe

/-- The strict Section 8 height lower bound is above `N⁻¹ᐟ²`. -/
theorem inverse_sqrt_le_of_smallAlpha_height {α s ε η : ℝ} (hα : 0 < α)
    (hs : s < α/2) (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hη : (N : ℝ)^(ε-s/α) ≤ η) : (N : ℝ)^(-(1/2 : ℝ)) ≤ η := by
  have h := (div_lt_iff₀ hα).mpr (by simpa only [mul_comm, div_eq_mul_inv, one_div] using hs)
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN)
    (show -(1/2 : ℝ) ≤ ε-s/α by linarith)).trans hη

/-- Absorb the denominator failure probability against any polynomial lower
bound on the target error. The two other terms retain the exact source error. -/
theorem eventually_inverseCavityExpectation_budget {k C A B V Q d m : ℝ}
    (hk : 0 ≤ k) (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hQ : 0 ≤ Q) (hd : 0 < d) (_hm : 0 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η →
      (N : ℝ)^(-(1/2 : ℝ)) ≤ η → ∀ R v e q : ℝ,
      d*(N : ℝ)^(-m) ≤ R → v ≤ V*R → e ≤ V*R → q ≤ Q*Real.exp (-(Real.log N)^2/C) →
      let ℓ := 1/(C*(Real.log N)^C)
      A*ℓ^(-k-1)*v + 2*B*ℓ^(-k)*e + 2*B*η^(-k)*q ≤ K*(Real.log N)^K*R := by
  let P := A*C^(k+1)*V+2*B*C^k*V+2*B*(Q/d)
  let K := max 1 (max (C*(k+1)) P)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hKP : P ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKexp : C*(k+1) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKexp' : C*k ≤ K := (mul_le_mul_of_nonneg_left (by linarith) hC.le).trans hKexp
  refine ⟨K,hK,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (C*(m+k/2)), hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hLbig hL₁ hN
  intro η hη hHeight R v e q hR hv he hq ℓ
  let L := Real.log N
  have hL₁' : 1 ≤ L := hL₁
  have hL : 0 < L := zero_lt_one.trans_le hL₁'
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hR₀ : 0 ≤ R := (mul_nonneg hd.le (Real.rpow_nonneg hN₀.le _)).trans hR
  have hℓ (a : ℝ) : ℓ^(-a) = C^a*L^(C*a) := by
    dsimp only [ℓ]
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg,
      Real.mul_rpow hC.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  have hEta : η^(-k) ≤ (N : ℝ)^(k/2) := by
    have hb : 0 < (N : ℝ)^(-(1/2 : ℝ)) := Real.rpow_pos_of_pos hN₀ _
    calc
      _ ≤ ((N : ℝ)^(-(1/2 : ℝ)))^(-k) := Real.rpow_le_rpow_of_nonpos hb hHeight (neg_nonpos.mpr hk)
      _ = _ := by rw [← Real.rpow_mul hN₀.le]; congr 1; ring
  have hDecay : Real.exp (-L^2/C) ≤ (N : ℝ)^(-(m+k/2)) := by
    rw [Real.rpow_def_of_pos hN₀]
    apply Real.exp_le_exp.mpr
    have hLM : C*(m+k/2) ≤ L := hLbig
    have h : m+k/2 ≤ L/C := (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hLM)
    have hh := mul_le_mul_of_nonneg_right h hL.le
    have heq : L/C*L = L^2/C := by ring
    rw [heq] at hh
    change -L^2/C ≤ L*(-(m+k/2))
    rw [neg_div]
    calc
      _ ≤ -((m+k/2)*L) := neg_le_neg hh
      _ = _ := by ring
  have hAbs : η^(-k)*q ≤ (Q/d)*R := by
    calc
      _ ≤ η^(-k)*(Q*Real.exp (-L^2/C)) := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hη.le _)
      _ ≤ (N : ℝ)^(k/2)*(Q*(N : ℝ)^(-(m+k/2))) :=
        mul_le_mul hEta (mul_le_mul_of_nonneg_left hDecay hQ) (by positivity) (by positivity)
      _ = Q*(N : ℝ)^(-m) := by
        rw [show (N : ℝ)^(k/2)*(Q*(N : ℝ)^(-(m+k/2))) = Q*((N : ℝ)^(k/2)*(N : ℝ)^(-(m+k/2))) by ring,
          ← Real.rpow_add hN₀, show k/2+(-(m+k/2)) = -m by ring]
      _ = (Q/d)*(d*(N : ℝ)^(-m)) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (div_nonneg hQ hd.le)
  have hLQ : 1 ≤ L^K := Real.one_le_rpow hL₁' hK.le
  have hL1 : L^(C*(k+1)) ≤ L^K := Real.rpow_le_rpow_of_exponent_le hL₁' hKexp
  have hL2 : L^(C*k) ≤ L^K := Real.rpow_le_rpow_of_exponent_le hL₁' hKexp'
  change A*ℓ^(-k-1)*v + 2*B*ℓ^(-k)*e + 2*B*η^(-k)*q ≤ K*L^K*R
  rw [show -k-1 = -(k+1) by ring, hℓ (k+1), hℓ k]
  calc
    _ ≤ A*(C^(k+1)*L^(C*(k+1)))*(V*R) +
        2*B*(C^k*L^(C*k))*(V*R) + 2*B*((Q/d)*R) := by
        have hTail : 2*B*η^(-k)*q ≤ 2*B*((Q/d)*R) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hAbs (by positivity)
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
          (mul_le_mul_of_nonneg_left he (by positivity))) hTail
    _ = (A*C^(k+1)*V)*L^(C*(k+1))*R +
        (2*B*C^k*V)*L^(C*k)*R + (2*B*(Q/d))*1*R := by ring
    _ ≤ (A*C^(k+1)*V)*L^K*R + (2*B*C^k*V)*L^K*R + (2*B*(Q/d))*L^K*R := by
        gcongr
    _ = P*L^K*R := by dsimp only [P]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKP (Real.rpow_nonneg hL.le _)) hR₀

end LevyProbe
