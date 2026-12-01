module

public import Gaussian.NativeIsotropicGrid
public import Gaussian.IsotropicMeshExtension

/-! The exact native real Gaussian isotropic local law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private theorem norm_spectral_sub_grid_le {n : ℕ} (hn : 0 < n)
    {lo hi floor H E η : ℝ} (hE : E ∈ Icc lo hi) (hη : η ∈ Icc floor H)
    (hFloor : 0 ≤ floor) (hH : H ≤ 1) (hWidth : hi-lo ≤ 2) :
    let M := n^5
    ∃ a k : Fin (M+1),
      let e := intervalGridPoint lo hi M a
      let v := bulkMeshHeight floor H M k
      ‖((E : ℂ)+(η : ℂ)*Complex.I)-((e : ℂ)+(v : ℂ)*Complex.I)‖ ≤ 3*(n : ℝ)^(-5 : ℝ) := by
  intro M
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hM : 0 < M := pow_pos hn _
  obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le hE hM
  obtain ⟨k,hk,hkNear⟩ := exists_bulkMeshHeight_dist_le hM hη
  let k' : Fin (M+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  let e := intervalGridPoint lo hi M a
  let v := bulkMeshHeight floor H M k
  have hWidth' : H-floor ≤ 1 := by linarith only [hH,hFloor]
  have hStep : ((M : ℝ))⁻¹ = N^(-5 : ℝ) := by
    change ((n^5 : ℕ) : ℝ)⁻¹ = _
    rw [Nat.cast_pow,Real.rpow_neg hN.le,Real.rpow_ofNat]
  have hmE : (hi-lo)/(M : ℝ) ≤ 2*N^(-5 : ℝ) := by
    rw [div_eq_mul_inv,hStep]
    exact mul_le_mul_of_nonneg_right hWidth (by positivity)
  have hmV : (H-floor)/(M : ℝ) ≤ N^(-5 : ℝ) := by
    rw [div_eq_mul_inv,hStep]
    exact (mul_le_mul_of_nonneg_right hWidth' (by positivity)).trans_eq (one_mul _)
  refine ⟨a,k',?_⟩
  change ‖((E : ℂ)+(η : ℂ)*Complex.I)-((e : ℂ)+(v : ℂ)*Complex.I)‖ ≤ _
  have hEq : ((E : ℂ)+(η : ℂ)*Complex.I)-((e : ℂ)+(v : ℂ)*Complex.I) =
      ((E-e : ℝ) : ℂ)+((η-v : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (ha.trans hmE) (hkNear.trans hmV)).trans_eq (by ring)

/-- `gijt1`: the native BHY isotropic Gaussian estimate, with the original
variance, spectral window, relative error and arbitrary failure exponent. -/
theorem isotropicGaussianLaw : IsotropicGaussianLaw := by
  intro δ κ D A hδ hκ hκ₁ _hD hA
  by_cases hδ₄ : δ < 1/4
  · obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (eventually_gaussianFrom_native_isotropic_grid
      (D := D) hδ hδ₄ hκ hκ₁ hA)
    obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (eventually_isotropicRelative_mesh_extension hδ.le)
    refine ⟨168,by norm_num,max n₀ n₁,?_⟩
    intro n hn hnPos x E₀ r η₀ s q _hq hr hr₁ hη₀ hscale hReg hs₀ hs₁
    let u := diagonalEntries (eigenvalue x)
    let U := (symmetricFill_isHermitian x).eigenvectorUnitary
    let a := orthogonalDirection U q
    let N := (n : ℝ)
    let lo := E₀-(1-κ)*r
    let hi := E₀+(1-κ)*r
    let floor := N^(4*δ-1)
    let H := 1-κ*r
    let M := n^5
    let R (η : ℝ) := N^(2*δ)/Real.sqrt (N*η)
    have hN : 1 ≤ N := Nat.one_le_cast.mpr hnPos
    have hN₀ : 0 < N := Nat.cast_pos.mpr hnPos
    have hFloor : 0 < floor := Real.rpow_pos_of_pos hN₀ _
    have hFloorInv : N⁻¹ ≤ floor := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ])
    have hs : 0 < s :=
      (mul_pos (Real.rpow_pos_of_pos hN₀ _) ((Real.rpow_pos_of_pos hN₀ _).trans_le hη₀)).trans_le hs₀
    have hsOne : s ≤ 1 := by
      have hp : N^(-δ) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hδ.le)
        rwa [Real.rpow_zero] at h
      exact hs₁.trans ((mul_le_mul_of_nonneg_right hp hr.le).trans
        (by simpa only [one_mul] using hr₁))
    have hDiag (i j : Fin n) (h : i ≠ j) : symmetricFill u i j = 0 := by
      unfold u
      rw [symmetricFill_diagonalEntries,Matrix.diagonal_apply_ne _ h]
    have hReg' : RegularAt u E₀ r η₀ 1 A := regularAt_diagonalEigenvalues hReg
    have hGrid := hn₀ n ((le_max_left n₀ n₁).trans hn) u E₀ r η₀ s a
      hr hr₁ hη₀ hscale hReg' hs₀ hs₁ hDiag
    change (gaussianFrom x s).real (isotropicDeviationSet x s (Icc lo hi) floor H q R) ≤ _
    rw [measureReal_isotropicDeviation_diagonalEigenvalues hnPos x hs.le (Icc lo hi) floor H q R]
    let μ := gaussianFrom u s
    let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
    let E (g : Fin (M+1)) := intervalGridPoint lo hi M g
    let v (k : Fin (M+1)) := bulkMeshHeight floor H M k
    let F := {y | ∃ g k, R (v k)/8*(comparisonQuadraticForm u s (E g) (v k) a).im <
      ‖directionalResolvent y (E g) (v k) a-comparisonQuadraticForm u s (E g) (v k) a‖}
    have hGrid' : μ.real F ≤ 168*N^(-D) := by
      have hEq (η : ℝ) : R η/8 = N^(2*δ)/(8*Real.sqrt (N*η)) := by unfold R; ring
      simpa only [μ,F,hEq,E,v,N,lo,hi,M,floor,H] using hGrid
    have hH : H ≤ 1 := sub_le_self _ (mul_nonneg hκ.le hr.le)
    have hWidth : hi-lo ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left hr₁ (sub_nonneg.mpr hκ₁.le)
      unfold lo hi
      linarith only [h,hκ]
    have hM : 0 < M := pow_pos hnPos _
    refine (measureReal_mono (s₂ := F) ?_).trans hGrid'
    rintro y ⟨e,η,hη,hBad⟩
    have hηM : η ∈ Icc floor H := ⟨hη.2.2.1,hη.2.2.2⟩
    obtain ⟨g,k,hNear⟩ := norm_spectral_sub_grid_le hnPos hη.1 hηM hFloor.le hH hWidth
    have hvF : floor ≤ v k := (bulkMeshHeight_mem_Icc (hηM.1.trans hηM.2) hM (Nat.le_of_lt_succ k.isLt)).1
    by_contra hy
    have hGood : ‖directionalResolvent y (E g) (v k) a-comparisonQuadraticForm u s (E g) (v k) a‖ ≤
        (N^(2*δ)/(8*Real.sqrt (N*v k)))*(comparisonQuadraticForm u s (E g) (v k) a).im := by
      have h := le_of_not_gt (fun ht => hy ⟨g,k,ht⟩)
      exact h.trans_eq (by unfold R; ring)
    have hExt := hn₁ n ((le_max_right n₀ n₁).trans hn) u y s e η (E g) (v k) a
      hs.le hsOne (by simpa only [Real.rpow_neg_one] using hFloorInv.trans hηM.1) (hηM.2.trans hH) hvF hNear hGood
    exact (not_lt_of_ge hExt) hBad
  · refine ⟨1,zero_lt_one,1,?_⟩
    intro n hn _ x E₀ r η₀ s q _ hr _ _ _ _ _ _
    have hN : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hFloor : 1 ≤ Real.rpow n (4*δ-1) := Real.one_le_rpow hN (by linarith only [le_of_not_gt hδ₄])
    have hEmpty : isotropicDeviationSet x s (Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r))
        (Real.rpow n (4*δ-1)) (1-κ*r) q
        (fun η => Real.rpow n (2*δ)/Real.sqrt ((n : ℝ)*η)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨E,η,hη,hBad⟩
      exact (not_lt_of_ge (hFloor.trans (hη.2.2.1.trans hη.2.2.2)))
        (sub_lt_self _ (mul_pos hκ hr))
    change (gaussianFrom x s).real (isotropicDeviationSet x s (Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r))
      (Real.rpow n (4*δ-1)) (1-κ*r) q
      (fun η => Real.rpow n (2*δ)/Real.sqrt ((n : ℝ)*η))) ≤ _
    rw [hEmpty,measureReal_empty]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end LevyProbe
