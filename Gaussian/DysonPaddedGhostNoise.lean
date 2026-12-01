module

public import Gaussian.BrownianCellMaximum
public import Gaussian.DysonSolutionPathSpace

/-! A native-normalized ghost noise has an exponentially small large-displacement event.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The Brownian part of (C.10) has an explicit two-sided maximal tail,
including the native factor `sqrt(2/N)` for every auxiliary coordinate. -/
theorem measureReal_dysonPaddedGhostNoise_excess_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {N noise : ℝ} (hN : 0 < N) (hNoise : 0 < noise)
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {B : Ω → DysonWindowPath n T}
    (hB : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, B ω t i = Real.sqrt (2/N)*W i t.val.toNNReal ω) :
    P.real {ω | ∃ t : Icc (0:ℝ) (T:ℝ), noise < ‖B ω t-B ω ⟨0,left_mem_Icc.2 (NNReal.coe_nonneg T)⟩‖} ≤
      2*(n:ℝ)*Real.exp (-(noise^2*N/(4*(T:ℝ)))) := by
  let c := Real.sqrt (2/N)
  let r := noise/c
  have hC : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hr : 0 < r := div_pos hNoise hC
  let event (i : Fin n) := {ω | ∃ u ≤ T, r < |W i (0+u) ω-W i 0 ω|}
  let bad := {ω | ∃ t : Icc (0:ℝ) (T:ℝ), noise < ‖B ω t-B ω ⟨0,left_mem_Icc.2 (NNReal.coe_nonneg T)⟩‖}
  have hSub : bad ≤ᵐ[P] ⋃ i, event i := by
    filter_upwards [hB] with ω hω
    rintro ⟨t,ht⟩
    let u := t.val.toNNReal
    have hu : u ≤ T := Real.toNNReal_le_iff_le_coe.2 t.property.2
    obtain ⟨i,hi⟩ : ∃ i, noise < ‖(B ω t-B ω ⟨0,left_mem_Icc.2 (NNReal.coe_nonneg T)⟩) i‖ := by
      by_contra! hAll
      exact (not_lt_of_ge ((pi_norm_le_iff_of_nonneg hNoise.le).2 hAll)) ht
    refine mem_iUnion.2 ⟨i,u,hu,?_⟩
    change noise < |B ω t i-B ω ⟨0,left_mem_Icc.2 (NNReal.coe_nonneg T)⟩ i| at hi
    rw [hω t i,hω ⟨0,left_mem_Icc.2 (NNReal.coe_nonneg T)⟩ i,Real.toNNReal_zero,← mul_sub,abs_mul,
      abs_of_pos hC] at hi
    rw [zero_add]
    apply (div_lt_iff₀ hC).2
    rw [mul_comm]
    exact hi
  have hCard : ∀ i : Fin n, P.real (event i) ≤ 2*Real.exp (-(r^2/(2*(T:ℝ)))) :=
    fun i => measureReal_brownian_cell_abs_increment_gt_le (hW i) 0 hT hr
  have hR : r^2/(2*(T:ℝ)) = noise^2*N/(4*(T:ℝ)) := by
    dsimp only [r,c]
    rw [div_pow,Real.sq_sqrt (by positivity)]
    have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
    field_simp [hN.ne',hT'.ne']
    <;> ring
  calc
    P.real bad ≤ P.real (⋃ i, event i) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hSub)
    _ ≤ ∑ i, P.real (event i) := measureReal_iUnion_fintype_le event
    _ ≤ ∑ _i : Fin n, 2*Real.exp (-(r^2/(2*(T:ℝ)))) := Finset.sum_le_sum fun i _ => hCard i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hR]; ring

end LevyProbe
