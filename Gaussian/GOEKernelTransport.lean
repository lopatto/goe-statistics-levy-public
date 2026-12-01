module

public import Gaussian.GOEKernelDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Transfer the finite even-GOE kernel identity from oscillator to unfolded coordinates. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation3`: the finite kernel density in the source's oscillator coordinates,
where the Gaussian weight is `exp(-x²/2)`. -/
def RawEvenGOEHermiteKernelIdentity : Prop :=
  ∀ (n k : ℕ), 0 < k → k ≤ n → Even n → ∃ r : (Fin k → ℝ) → ℝ,
    Measurable r ∧
    (∀ᵐ a ∂(volume : Measure (Fin k → ℝ)), 0 ≤ r a ∧
      r a ^ 2 = Matrix.det (Matrix.of fun i j : Fin k × Fin 2 =>
        goeHermiteRawKernel n (a i.1) (a j.1) i.2 j.2)) ∧
    ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ a, F (fun i => Real.sqrt ((n : ℝ) / 2) * a i) ∂correlation (goe n) k) = ∫ a, F a * r a

/-- `universalityperturbation3`: the change of variables preserves the factorial test
and gives the normalized kernel determinant by the exact Jacobian factor. -/
theorem evenGOEHermiteKernelIdentity_of_raw (h : RawEvenGOEHermiteKernelIdentity) :
    EvenGOEHermiteKernelIdentity := by
  intro n k hk hkn hEven
  have hn := hk.trans_le hkn
  obtain ⟨r, hr, hkernel, hraw⟩ := h n k hk hkn hEven
  let d := goeHermiteMicroscopicScale n
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  let μ : Measure (Fin k → ℝ) := volume
  have hg : Measurable (fun a : Fin k → ℝ => d • a) := by fun_prop
  have hmap : QuasiMeasurePreserving (fun a : Fin k → ℝ => d • a) μ μ := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul μ hd.ne']
    exact Measure.smul_absolutelyContinuous
  let r' (a : Fin k → ℝ) := d ^ k * r (d • a)
  refine ⟨r', (hr.comp hg).const_mul _, ?_, ?_⟩
  · filter_upwards [hmap.ae hkernel] with a ha
    refine ⟨mul_nonneg (pow_nonneg hd.le _) ha.1, ?_⟩
    unfold r'
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, ha.2]
    exact (det_goeHermiteUnfoldedKernel hn a).symm
  · intro F hF hsupp
    let G (a : Fin k → ℝ) := F (d⁻¹ • a)
    have hG : ContDiff ℝ ∞ G := hF.comp (ContDiff.const_smul _ contDiff_id)
    have hGsupp : HasCompactSupport G := hsupp.comp_smul (inv_ne_zero hd.ne')
    have hargs (a : Fin k → ℝ) : d⁻¹ • (fun i : Fin k => Real.sqrt ((n : ℝ) / 2) * a i) =
        fun i => (n : ℝ) * semicircleDensity 0 * a i := by
      funext i
      change d⁻¹ * (Real.sqrt ((n : ℝ) / 2) * a i) = _
      rw [← goeHermiteMicroscopicScale_mul_unfolding hn]
      change d⁻¹ * ((d * ((n : ℝ) * semicircleDensity 0)) * a i) = _
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    have hfac : factorialTest (goe n) 0 (semicircleDensity 0) F = ∫ a, G a * r a := by
      rw [← hraw G hG hGsupp]
      simp only [factorialTest, sub_zero, G, hargs]
    rw [hfac]
    have hchange := Measure.integral_comp_inv_smul_of_nonneg μ (fun a : Fin k → ℝ => F a * r (d • a)) hd.le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_smul, mul_inv_cancel₀ hd.ne',
      one_smul, smul_eq_mul] at hchange
    change (∫ a, G a * r a) = ∫ a, F a * (d ^ k * r (d • a))
    rw [hchange, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    ring

end LevyProbe
