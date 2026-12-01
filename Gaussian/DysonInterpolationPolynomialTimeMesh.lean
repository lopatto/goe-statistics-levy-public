module

public import Gaussian.DysonBrownianMeshMaximum
public import Gaussian.InterpolationTraceUniformGrid

/-! The Brownian path modulus supplies the actual all-label polynomial mesh event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u v

namespace LevyProbe

/-- The single Brownian signal gives an arbitrary-power bound for every
interpolation label and every time in every left mesh cell. -/
theorem eventually_measureReal_dyson_polynomialTimeMesh_bad_le_of_stepRoom (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} {A : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hR : T+((n : ℝ)^16)⁻¹ ≤ R) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω)),
    let τ := ((n : ℝ)^16)⁻¹
    let S := fun j : Fin (n^16+1) => intervalGridPoint 0 T (n^16) j
    P.real {ω | ∃ j : Fin (n^16+1), ∃ α : A, ∃ t ∈ Icc (S j) (S j+τ),
      ∃ i : Fin n, ((n : ℝ)^3)⁻¹ < |x α ω t i-x α ω (S j) i|} ≤ (n : ℝ)^(-D) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    eventually_brownian_mesh_tail_le (C := 4) (p := 17) (D := D) (by norm_num)] with n hn hPoly
  intro Ω A _ P W hW x R σ T hT _hT₁ hR hσ hσ₁ hGraph τ S
  have hn₀ : 0 < n := by omega
  let _ : IsProbabilityMeasure P := (hW ⟨0,hn₀⟩).isGaussianProcess.isProbabilityMeasure
  let N : ℝ := n
  have hN₃ : 3 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := by linarith only [hN₃]
  have hτ : 0 < τ := by positivity
  let τNN : ℝ≥0 := ⟨τ,hτ.le⟩
  have hS (j : Fin (n^16+1)) : S j ∈ Icc (0 : ℝ) T :=
    intervalGridPoint_mem_Icc hT (pow_pos hn₀ _) j
  let s (j : Fin (n^16+1)) : ℝ≥0 := ⟨S j,(hS j).1⟩
  have hCells (j : Fin (n^16+1)) : (s j : ℝ)+(τNN : ℝ) ≤ R := by
    change S j+τ ≤ R
    exact (add_le_add_left (hS j).2 τ).trans hR
  have hCont : ∀ᵐ ω ∂P, ContinuousOn (fun (t : ℝ) (i : Fin n) => σ*W i t.toNNReal ω) (Icc (0 : ℝ) R) := by
    filter_upwards [ae_all_iff.2 fun i => (hW i).cont] with ω hω
    exact (continuous_pi fun i => continuous_const.mul ((hω i).comp continuous_real_toNNReal)).continuousOn
  have hb : 0 < (N^7)⁻¹ := by positivity
  have hLaw := measureReal_dyson_brownian_cells_bad_le hn₀ hW hσ hGraph hCont s
    (show 0 < τNN from hτ) hCells hb
  have hTh := dysonCellBound_le_inv_cube hN₃ hσ hσ₁ hτ.le (show τ ≤ (N^16)⁻¹ from le_rfl)
  refine ((measureReal_mono ?_).trans hLaw).trans ?_
  · rintro ω ⟨j,a,t,ht,i,hi⟩
    exact ⟨j,a,t,ht,i,hTh.trans_lt hi⟩
  · have hC : ((n^16+1 : ℕ) : ℝ) ≤ 2*N^16 := by
      push_cast
      change N^16+1 ≤ 2*N^16
      linarith only [show 1 ≤ N^16 from one_le_pow₀ hN₁]
    calc
      _ ≤ (2*N^16)*N*(2*Real.exp (-(((N^7)⁻¹)^2/(2*τ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hN.le) (by positivity)
      _ = 4*N^((17:ℝ))*Real.exp (-(((N^7)⁻¹)^2/(2*τ))) := by rw [show N^(17:ℝ) = N^(17:ℕ) from Real.rpow_natCast N 17]; ring
      _ ≤ N^(-D) := hPoly τ hτ le_rfl

/-- The single Brownian signal gives an arbitrary-power bound for every
interpolation label and every time in every left mesh cell. -/
theorem eventually_measureReal_dyson_polynomialTimeMesh_bad_le (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} {A : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hR : T+1 ≤ R) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω)),
    let τ := ((n : ℝ)^16)⁻¹
    let S := fun j : Fin (n^16+1) => intervalGridPoint 0 T (n^16) j
    P.real {ω | ∃ j : Fin (n^16+1), ∃ α : A, ∃ t ∈ Icc (S j) (S j+τ),
      ∃ i : Fin n, ((n : ℝ)^3)⁻¹ < |x α ω t i-x α ω (S j) i|} ≤ (n : ℝ)^(-D) := by
  filter_upwards [eventually_measureReal_dyson_polynomialTimeMesh_bad_le_of_stepRoom D,
    eventually_ge_atTop (1 : ℕ)] with n hStep hn
  intro Ω A _ P W hW x R σ T hT hT₁ hR hσ hσ₁ hGraph
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ : ((n : ℝ)^16)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  exact hStep hW hT hT₁ ((add_le_add_right hτ T).trans hR) hσ hσ₁ hGraph

end LevyProbe
