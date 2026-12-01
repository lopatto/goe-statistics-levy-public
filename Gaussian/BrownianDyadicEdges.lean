module

public import Gaussian.BrownianDyadicTimes
public import TauCeti.Probability.Process.Kolmogorov.Edges
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! A single geometric edge bound on every compact horizon of the countable Brownian law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace LevyProbe

/-- Adjacent points at mesh `2⁻ᵈ` of the nonnegative dyadic grid are exactly
one mesh interval apart. -/
theorem edist_brownianDyadicTime_succ (d k : ℕ) :
    edist (brownianDyadicTime d k) (brownianDyadicTime d (k+1)) =
      (((1/2:ℝ≥0):ℝ≥0∞))^d := by
  have he : (brownianDyadicTime d (k+1):ℝ)-(brownianDyadicTime d k:ℝ) = (1/2:ℝ)^d := by
    rw [coe_brownianDyadicTime,coe_brownianDyadicTime,← sub_div,one_div_pow]
    push_cast
    congr 1
    ring
  have hDist : dist (brownianDyadicTime d k) (brownianDyadicTime d (k+1)) = (1/2:ℝ)^d := by
    change |(brownianDyadicTime d k:ℝ)-(brownianDyadicTime d (k+1):ℝ)| = _
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
  rw [edist_dist,hDist,ENNReal.ofReal_pow (by positivity)]
  rw [show (1/2:ℝ) = ((1/2:ℝ≥0):ℝ) from by norm_num,ENNReal.ofReal_coe_nnreal]

/-- A countable Gaussian projective process has a geometric adjacent-edge
modulus simultaneously on every fixed integer horizon. Fourth moments and
the finite edge count are sufficient, with no continuity premise. -/
theorem ae_brownianDyadic_edges_bound {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    {P : Measure (S → ℝ)}
    (hX : IsKolmogorovProcess (fun (s : S) (f : S → ℝ) => f s) P 4 2 3) :
    ∀ᵐ f ∂P, ∀ K : ℕ, ∃ C : ℝ≥0, ∀ (d k : ℕ), k < (K+1)*2^d →
      |f ⟨brownianDyadicTime d (k+1),hS (brownianDyadicTime_mem d (k+1))⟩-
        f ⟨brownianDyadicTime d k,hS (brownianDyadicTime_mem d k)⟩|
        ≤ (C:ℝ)*(9/10:ℝ)^d := by
  apply ae_all_iff.2
  intro K
  let count (d : ℕ) := (K+1)*2^d
  let s (d : ℕ) (k : Fin (count d)) : S := ⟨brownianDyadicTime d k.val,hS (brownianDyadicTime_mem d k.val)⟩
  let t (d : ℕ) (k : Fin (count d)) : S := ⟨brownianDyadicTime d (k.val+1),hS (brownianDyadicTime_mem d (k.val+1))⟩
  have hCount (d : ℕ) : (count d:ℝ≥0) ≤ ((K+1:ℕ):ℝ≥0)*(2:ℝ≥0)^d := by
    dsimp only [count]
    push_cast
    exact le_rfl
  have hEdge (d : ℕ) (k : Fin (count d)) :
      edist (s d k) (t d k) ≤ (((1/2:ℝ≥0):ℝ≥0∞))^d :=
    (edist_brownianDyadicTime_succ d k.val).le
  have hRatio : (2:ℝ≥0)*(1/2:ℝ≥0)^(2:ℝ)/(9/10:ℝ≥0)^(4:ℝ) < 1 := by
    rw [show (2:ℝ) = (2:ℕ) from rfl,show (4:ℝ) = (4:ℕ) from rfl,NNReal.rpow_natCast,NNReal.rpow_natCast]
    norm_num
  have h := hX.IsAEKolmogorovProcess.ae_exists_edist_le_mul_pow (s:=s) (t:=t)
    (by norm_num : (9/10:ℝ≥0) ≠ 0) hCount hEdge hRatio
  filter_upwards [h] with f hf
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,fun d k hk => ?_⟩
  have hh := hC d ⟨k,hk⟩
  change edist (f (s d ⟨k,hk⟩)) (f (t d ⟨k,hk⟩)) ≤ _ at hh
  rw [edist_nndist,← ENNReal.coe_pow,← ENNReal.coe_mul,ENNReal.coe_le_coe] at hh
  have hr := NNReal.coe_le_coe.2 hh
  rw [coe_nndist,Real.dist_eq,abs_sub_comm] at hr
  exact hr

end LevyProbe
