module

public import Gaussian.DysonCommonSignal

/-! Exact parabolic space-time scaling of a Dyson path driven by an additive signal. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- A positive space dilation exactly changes the reciprocal force by the
inverse dilation factor. -/
theorem dysonRepulsion_smul {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    dysonRepulsion (a • x) i = a⁻¹*dysonRepulsion x i := by
  unfold dysonRepulsion
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_inv_rev]
  simp_rw [← Finset.sum_mul]
  ring

/-- Multiplying space by `a` and length of time by `a^2` preserves
the original Dyson diffusion normalization. This is an exact continuous
integral identity for each path. -/
theorem DysonPathOn.dilate {n : ℕ} {T : ℝ} {B X : ℝ → Fin n → ℝ} (hX : DysonPathOn T B X)
    {a : ℝ} (ha : 0 < a) :
    DysonPathOn (a^2*T) (fun t => a • B (t/a^2)) (fun t => a • X (t/a^2)) := by
  have hs : 0 < a^2 := by positivity
  have hMap : MapsTo (fun t : ℝ => t/a^2) (Icc 0 (a^2*T)) (Icc 0 T) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hs.le,(div_le_iff₀ hs).2 (by simpa only [mul_comm T] using ht.2)⟩
  constructor
  · exact (hX.continuousOn.comp (continuous_id.div_const (a^2)).continuousOn hMap).const_smul a
  · intro t ht i j hij
    exact mul_lt_mul_of_pos_left (hX.strictMono _ (hMap ht) hij) ha
  · intro t ht i
    have h := hX.integral_eq (t/a^2) (hMap ht) i
    have hSub : (∫ v in (0:ℝ)..t, dysonRepulsion (X (v/a^2)) i) =
        a^2*(∫ v in (0:ℝ)..(t/a^2),dysonRepulsion (X v) i) := by
      simpa only [zero_div,smul_eq_mul] using (intervalIntegral.integral_comp_div
        (a:=(0:ℝ)) (b:=t) (fun v => dysonRepulsion (X v) i) hs.ne')
    simp only [Pi.smul_apply,smul_eq_mul,zero_div,dysonRepulsion_smul,
      intervalIntegral.integral_const_mul,hSub]
    rw [h]
    field_simp
    <;> ring

end LevyProbe
