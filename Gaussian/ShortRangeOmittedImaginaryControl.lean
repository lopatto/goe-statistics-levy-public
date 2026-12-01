module

public import Gaussian.ShortRangeOmittedLargeN
public import Gaussian.SpectralMeasureStieltjes
import Mathlib.Analysis.Complex.Basic

/-! The empirical Poisson bounds follow from the same local law as F4. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- A bounded reference imaginary part and the quantitative local law imply the
empirical imaginary bound at the same height. -/
theorem stieltjesVector_im_le_of_reference_local_law {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (μ : MeasureTheory.Measure ℝ) (E : ℝ) {η R C : ℝ}
    (hN : 0 < Fintype.card ι) (hη : 0 < η)
    (hSmall : R ≤ (Fintype.card ι:ℝ)*η) :
    let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
    ‖stieltjesVector v z-spectralMeasureStieltjes μ z‖ ≤ R/((Fintype.card ι:ℝ)*η) →
    (spectralMeasureStieltjes μ z).im ≤ C → (stieltjesVector v z).im ≤ C+1 := by
  intro z hLocal hRef
  have hError : R/((Fintype.card ι:ℝ)*η) ≤ 1 :=
    (div_le_iff₀ (mul_pos (Nat.cast_pos.2 hN) hη)).2 (by simpa only [one_mul] using hSmall)
  have h := (Complex.im_le_norm (stieltjesVector v z-spectralMeasureStieltjes μ z)).trans
    (hLocal.trans hError)
  rw [Complex.sub_im] at h
  linarith only [h,hRef]

/-- With `ε < δ`, the normalized local-law error is at most one uniformly for
every allowed height `η ≥ N^(δ−1)`, for all large array sizes. -/
theorem eventually_shortRange_local_law_error_le_one {A ε δ : ℝ} (hExp : ε < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, (n:ℝ)^δ/(n:ℝ) ≤ η →
      A*(n:ℝ)^ε ≤ (n:ℝ)*η := by
  have hPow : Tendsto (fun n : ℕ => (n:ℝ)^(δ-ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hExp)).comp tendsto_natCast_atTop_atTop
  have hBig : ∀ᶠ n : ℕ in atTop, A ≤ (n:ℝ)^(δ-ε) :=
    hPow.eventually (eventually_ge_atTop _)
  filter_upwards [hBig,eventually_ge_atTop (1:ℕ)] with n hn hN η hη
  have hNp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_one.trans_le hN)
  have h := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hNp.le ε)
  rw [← Real.rpow_add hNp,sub_add_cancel] at h
  exact h.trans (by rw [mul_comm]; exact (div_le_iff₀ hNp).1 hη)

end LevyProbe
