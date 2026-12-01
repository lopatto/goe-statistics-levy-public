module

public import Gaussian.BrownianDyadicEdges
public import Gaussian.BrownianDyadicExtension

/-! The deterministic continuous extension agrees with every prescribed countable-time observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace LevyProbe

/-- The left dyadic time error is at most one mesh width in extended distance. -/
theorem edist_brownianDyadicApprox_le (d : ℕ) (t : ℝ≥0) :
    edist (brownianDyadicApprox d t) t ≤ (((1/2:ℝ≥0):ℝ≥0∞))^d := by
  rw [edist_dist,← ENNReal.coe_pow,← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change |(brownianDyadicApprox d t:ℝ)-(t:ℝ)| ≤ ((1/2:ℝ≥0)^d:ℝ)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (brownianDyadicApprox_le d t)))]
  rw [show ((1/2:ℝ≥0):ℝ) = (1/2:ℝ) from by norm_num]
  exact (sub_brownianDyadicApprox_lt d t).le

/-- If an extra deterministic time has been included in the projective
family, the modulus along the left samples makes the continuous extension
agree there almost surely. -/
theorem ae_brownianDyadicExtension_eq_eval {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    {P : Measure (S → ℝ)}
    (hX : IsKolmogorovProcess (fun (s : S) (f : S → ℝ) => f s) P 4 2 3) (t : S) :
    ∀ᵐ f ∂P, brownianDyadicExtension hS f t.val = f t := by
  let left (d : ℕ) (_ : Fin 1) : S :=
    ⟨brownianDyadicApprox d t.val,hS (brownianDyadicTime_mem d (brownianDyadicFloor d t.val))⟩
  let right (_ : ℕ) (_ : Fin 1) : S := t
  have hCard (d : ℕ) : ((1:ℕ):ℝ≥0) ≤ (1:ℝ≥0)*(2:ℝ≥0)^d := by
    rw [Nat.cast_one,one_mul]
    exact one_le_pow₀ (by norm_num)
  have hEdge (d : ℕ) (k : Fin 1) : edist (left d k) (right d k) ≤ (((1/2:ℝ≥0):ℝ≥0∞))^d :=
    edist_brownianDyadicApprox_le d t.val
  have hRatio : (2:ℝ≥0)*(1/2:ℝ≥0)^(2:ℝ)/(9/10:ℝ≥0)^(4:ℝ) < 1 := by
    rw [show (2:ℝ) = (2:ℕ) from rfl,show (4:ℝ) = (4:ℕ) from rfl,NNReal.rpow_natCast,NNReal.rpow_natCast]
    norm_num
  have h := hX.IsAEKolmogorovProcess.ae_exists_edist_le_mul_pow (s:=left) (t:=right)
    (C:=1) (by norm_num : (9/10:ℝ≥0) ≠ 0) hCard hEdge hRatio
  filter_upwards [h,ae_brownianDyadic_edges_bound hS hX] with f hf hEdges
  obtain ⟨C,hC⟩ := hf
  have hEst (d : ℕ) : dist (brownianDyadicValue hS f d t.val) (f t) ≤ (C:ℝ)*(9/10:ℝ)^d := by
    have h₀ := hC d 0
    rw [edist_nndist,← ENNReal.coe_pow,← ENNReal.coe_mul,ENNReal.coe_le_coe] at h₀
    exact NNReal.coe_le_coe.2 h₀
  have hFinite : Tendsto (fun d => brownianDyadicValue hS f d t.val) atTop (𝓝 (f t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) hEst
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9/10:ℝ)) (by norm_num)).const_mul (C:ℝ)
  obtain ⟨K,hK⟩ := exists_nat_gt (t.val:ℝ)
  have ht : t.val ≤ (K:ℝ≥0) := NNReal.coe_le_coe.1 (by exact_mod_cast hK.le)
  obtain ⟨C',hC'⟩ := hEdges K
  exact tendsto_nhds_unique
    (tendsto_brownianDyadicValue_of_edges hS f (NNReal.coe_nonneg C') hC' ht).1 hFinite

end LevyProbe
