module

public import Gaussian.LSYNativePrimitiveAmplitude
public import Gaussian.ShortRangeDuhamelPowerScales

/-! A freely chosen small starting rigidity exponent controls the native shift. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- A rank window of power θ suffices to localize the shift when the
physical cutoff and the initial rigidity errors fit strictly below it.
The exponent β depends only on the independently chosen rigidity
exponent ξ, while the elapsed time may be fixed by the comparison clock. -/
theorem eventually_lsy_native_cutoff_shift_amplitude_of_grid {ρ : ℝ≥0} (hρ : 0 < ρ)
    {ξ β ω θ rExp K C : ℝ} (hξ : 0 < ξ) (hξβ : ξ < β) (hξω : ξ < ω)
    (hξθ : ξ < θ) (hRθ : rExp < θ) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (center lo hi : Fin n), let N := (n:ℝ)
      let k := ⌊N^θ⌋₊
      (lo:ℝ) = (center:ℝ)-(k:ℝ) → (hi:ℝ) = (center:ℝ)+(k:ℝ) →
      ∀ (time cutoff : ℝ≥0), N^(ω-1) ≤ (time:ℝ) → time ≤ cutoff →
      ∀ R : ℝ, 0 < R → R ≤ K*N^(rExp-1) →
      ∀ (x a : Fin n → ℝ), Monotone x → Monotone a →
      (∀ i ∈ Finset.Icc lo hi, |x i-a i| ≤ C*N^(ξ-1) ∧
        |a i-(((i:ℝ)-(center:ℝ))/N)/(ρ:ℝ)| ≤ C*N^(ξ-1)) →
      let F := cutoffShiftPrimitive (scaledShiftCutoff R)
        (truncatedCauchyLebesgueDensity time ρ cutoff)
      |∑ i : Fin n, (F (x i)-F (a i))| ≤ N^β/2 := by
  obtain ⟨B,hB,hAmp⟩ := exists_abs_native_cutoff_shift_le_of_rank_grid hρ
  let ζ := max ξ rExp
  have hρθ : 0 < (ρ:ℝ) := hρ
  have hθ := hξ.trans hξθ
  have hω := hξ.trans hξω
  have hζ : ζ < θ := max_lt hξθ hRθ
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (2*(2*K+2*C)*(ρ:ℝ)) (sub_pos.mpr hζ),
    eventually_shortRangeConstant_le_nat_rpow (2*C*(ρ:ℝ)) (sub_pos.mpr hξω),
    eventually_shortRangeConstant_le_nat_rpow (2*B*C) (sub_pos.mpr hξβ),
    eventually_shortRangeConstant_le_nat_rpow 2 hθ] with n hn hSpace hTime hFinal hTwo
  intro center lo hi N k hLo hHi time cutoff ht hCut R hR hRadius x a hx ha hGrid F
  have h₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le h₁
  have ht₀ : 0 < time := (Real.rpow_pos_of_pos hN _).trans_le ht
  have hk : N^θ/2 ≤ (k:ℝ) := by
    have h := Nat.lt_floor_add_one (N^θ)
    change N^θ < (k:ℝ)+1 at h
    linarith only [h,(show (2:ℝ) ≤ N^θ from hTwo)]
  have hEnds : lo ≤ hi := by
    have h : (lo:ℝ) ≤ (hi:ℝ) := by linarith only [hLo,hHi,(Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
    exact_mod_cast h
  let E := C*N^(ξ-1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hRoom : 2*R+2*E ≤ (k:ℝ)/(N*(ρ:ℝ)) := by
    have hExp₁ := Real.rpow_le_rpow_of_exponent_le h₁ (sub_le_sub_right (le_max_left ξ rExp) 1)
    have hExp₂ := Real.rpow_le_rpow_of_exponent_le h₁ (sub_le_sub_right (le_max_right ξ rExp) 1)
    have hSize : 2*R+2*E ≤ (2*K+2*C)*N^(ζ-1) := by
      have hR' := hRadius.trans (mul_le_mul_of_nonneg_left hExp₂ hK)
      have hE' := mul_le_mul_of_nonneg_left hExp₁ hC
      change E ≤ C*N^(ζ-1) at hE'
      linarith only [hR',hE']
    have hSpace' := mul_le_mul_of_nonneg_right hSpace (Real.rpow_nonneg hN.le (ζ-1))
    change 2*(2*K+2*C)*(ρ:ℝ)*N^(ζ-1) ≤ N^(θ-ζ)*N^(ζ-1) at hSpace'
    rw [← Real.rpow_add hN,show θ-ζ+(ζ-1)=θ-1 by ring] at hSpace'
    have hTheta : N^(θ-1) = N^θ/N := by rw [Real.rpow_sub hN,Real.rpow_one]
    rw [hTheta] at hSpace'
    have hScale := mul_le_mul_of_nonneg_right hSize (by positivity : 0 ≤ N*(ρ:ℝ))
    have hCalc := (le_div_iff₀ hN).mp hSpace'
    apply (le_div_iff₀ (mul_pos hN hρθ)).2
    linarith only [hScale,hCalc,hk]
  have hNear : 2*E ≤ (time:ℝ)/(ρ:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hTime (Real.rpow_nonneg hN.le (ξ-1))
    change 2*C*(ρ:ℝ)*N^(ξ-1) ≤ N^(ω-ξ)*N^(ξ-1) at h
    rw [← Real.rpow_add hN,show ω-ξ+(ξ-1)=ω-1 by ring] at h
    exact (le_div_iff₀ hρθ).2 (by unfold E; linarith only [h,ht])
  have hMesh : N⁻¹ ≤ (time:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hω] : (-1:ℝ) ≤ ω-1)).trans ht
  have hGl := hGrid lo (Finset.mem_Icc.mpr ⟨le_rfl,hEnds⟩)
  have hGu := hGrid hi (Finset.mem_Icc.mpr ⟨hEnds,le_rfl⟩)
  rw [hLo,sub_sub_cancel_left,div_div,neg_div] at hGl
  rw [hHi,add_sub_cancel_left,div_div] at hGu
  have hLT : x lo ≤ -(2*R) ∧ a lo ≤ -(2*R) := by
    have h₁' := (abs_le.mp hGl.1).2
    have h₂' := (abs_le.mp hGl.2).2
    exact ⟨by linarith only [h₁',h₂',hRoom],by linarith only [h₂',hRoom,hE]⟩
  have hUT : 2*R ≤ x hi ∧ 2*R ≤ a hi := by
    have h₁' := (abs_le.mp hGu.1).1
    have h₂' := (abs_le.mp hGu.2).1
    exact ⟨by linarith only [h₁',h₂',hRoom],by linarith only [h₂',hRoom,hE]⟩
  refine (hAmp hn center lo hi ht₀ hCut hR hE hMesh x a hx ha hLT hUT
    (fun i hi => (hGrid i hi).1) (fun i hi => (add_le_add (hGrid i hi).2
       (hGrid i hi).1).trans (by simpa only [two_mul] using hNear))).trans ?_
  have h := mul_le_mul_of_nonneg_right hFinal (Real.rpow_nonneg hN.le ξ)
  change 2*B*C*N^ξ ≤ N^(β-ξ)*N^ξ at h
  rw [← Real.rpow_add hN,sub_add_cancel] at h
  have hEq : N*E = C*N^ξ := by
    unfold E
    rw [mul_left_comm]
    congr 1
    calc
      _ = N^(1:ℝ)*N^(ξ-1) := by rw [Real.rpow_one]
      _ = N^ξ := by rw [← Real.rpow_add hN,show 1+(ξ-1)=ξ by ring]
  rw [mul_assoc B N E,hEq]
  linarith only [h]

end LevyProbe
