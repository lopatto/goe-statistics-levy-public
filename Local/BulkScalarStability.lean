module

public import Limiting.FixedPoint
import Limiting.ScalarLipschitz
import Limiting.ScalarStability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar residual stability at the starting height and inside the bulk corridor. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace LevyProbe

private theorem bulk_traceTarget_triangle (α : ℝ) (z X Y : ℂ) :
    ‖Complex.I*X-stieltjes α z‖ ≤
      ‖X-psi α z Y‖+‖psi α z Y-psi α z (fixedPoint α z)‖ := by
  rw [stieltjes, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  simpa only [sub_add_sub_cancel] using
    norm_add_le (X-psi α z Y) (psi α z Y-psi α z (fixedPoint α z))

/-- The bulk bootstrap starts at a height depending only on α. At that
height the scalar map is a contraction on the entire source sector. -/
theorem exists_bulkHigh_residual_bound {α : ℝ} (hα : 1 < α) (hα₂ : α < 2) :
    ∃ H > (1 : ℝ), ∀ z X Y : ℂ, H ≤ z.im → sector (α/2) Y →
      ‖Y-fixedPoint α z‖+‖Complex.I*X-stieltjes α z‖ ≤
        3*‖Y-phi α z Y‖+‖X-psi α z Y‖ := by
  have hα₀ := zero_lt_one.trans hα
  obtain ⟨C,hC,hMap⟩ := scalarMapping_lipschitz hα hα₂
  have hφlim : Tendsto (fun t : ℝ => C*t^(-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα₀).const_mul C
  have hψlim : Tendsto (fun t : ℝ => C*t^(-1-α/2)) atTop (𝓝 0) := by
    have he : 0 < 1+α/2 := by positivity
    convert (tendsto_rpow_neg_atTop he).const_mul C using 1
    · ext t
      congr 2
      ring
    · simp
  have hHalf : (1/2 : ℝ) ∈ Ioi 0 := by norm_num
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((hφlim.eventually (Iio_mem_nhds hHalf)).and
      (hψlim.eventually (Iio_mem_nhds hHalf)))
  let H := max 2 M
  have hH : 1 < H := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨H,hH,?_⟩
  intro z X Y hz hY
  have hZ : 0 < z.im := (zero_lt_one.trans hH).trans_le hz
  have hNorm : M ≤ ‖z‖ := (le_max_right _ _).trans (hz.trans (Complex.im_le_norm z))
  obtain ⟨hφ,hψ⟩ := hM ‖z‖ hNorm
  have hy := fixedPoint_spec hα₀ hα₂ hZ
  let y := fixedPoint α z
  have hphi : ‖phi α z Y-phi α z y‖ ≤ ‖Y-y‖/2 :=
    (hMap hZ hY hy.1).1.trans (by
      have h := mul_le_mul_of_nonneg_right hφ.le (norm_nonneg (Y-y))
      linarith only [h])
  have hpsi : ‖psi α z Y-psi α z y‖ ≤ ‖Y-y‖/2 :=
    (hMap hZ hY hy.1).2.trans (by
      have h := mul_le_mul_of_nonneg_right hψ.le (norm_nonneg (Y-y))
      linarith only [h])
  have hdist : ‖Y-y‖ ≤ 2*‖Y-phi α z Y‖ := by
    have h := norm_add_le (Y-phi α z Y) (phi α z Y-phi α z y)
    rw [sub_add_sub_cancel, show phi α z y = y from hy.2] at h
    rw [show phi α z y = y from hy.2] at hphi
    linarith only [h,hphi]
  have htrace := bulk_traceTarget_triangle α z X Y
  change ‖Y-y‖+‖Complex.I*X-stieltjes α z‖ ≤ _
  linarith only [htrace,hpsi,hdist]

/-- Away from zero, the compact scalar fixed-point residual estimate also
controls the corresponding mean trace through the source ψ estimate. -/
theorem exists_bulkCompact_residual_bound {α a B : ℝ} (hα : 1 < α) (hα₂ : α < 2)
    (ha : 0 < a) (hB : 0 < B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ z X Y : ℂ, 0 < z.im → a ≤ ‖z‖ → ‖z‖ ≤ B → sector (α/2) Y →
      ‖Y-fixedPoint α z‖ ≤ r →
      ‖Y-fixedPoint α z‖+‖Complex.I*X-stieltjes α z‖ ≤
        C*(‖Y-phi α z Y‖+‖X-psi α z Y‖) := by
  have hα₀ := zero_lt_one.trans hα
  obtain ⟨r,A,hr,hA,hφ⟩ := uniform_phi_residual_bound hα₀ hα₂ hB
  obtain ⟨C,hC,hMap⟩ := scalarMapping_lipschitz hα hα₂
  let P := C*a^(-1-α/2)
  have hP : 0 ≤ P := mul_nonneg hC.le (Real.rpow_nonneg ha.le _)
  refine ⟨r,1+(1+P)*A,hr,by positivity,?_⟩
  intro z X Y hz hzmin hzmax hY hyNear
  let y := fixedPoint α z
  have hy := fixedPoint_spec hα₀ hα₂ hz
  have hdist := hφ z Y hz hzmax hyNear
  have hExp : ‖z‖^(-1-α/2) ≤ a^(-1-α/2) :=
    Real.rpow_le_rpow_of_nonpos ha hzmin (by linarith)
  have hpsi : ‖psi α z Y-psi α z y‖ ≤ P*‖Y-y‖ :=
    (hMap hz hY hy.1).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp hC.le) (norm_nonneg _))
  have htr := bulk_traceTarget_triangle α z X Y
  have hD := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 1+P)
  have h₀ : 0 ≤ ‖Y-phi α z Y‖ := norm_nonneg _
  have h₁ : 0 ≤ ‖X-psi α z Y‖ := norm_nonneg _
  change ‖Y-y‖+‖Complex.I*X-stieltjes α z‖ ≤ _
  nlinarith only [htr,hpsi,hD,h₀,mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+P) hA.le) h₁]

end LevyProbe
