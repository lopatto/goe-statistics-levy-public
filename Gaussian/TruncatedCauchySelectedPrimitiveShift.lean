module

public import Gaussian.TruncatedCauchySelectedRowSync
public import Gaussian.TruncatedCauchyLabelWindow
public import Gaussian.ShiftSelectedPrimitiveCutoff

/-! The selected weighted start equals the physical difference of cutoff primitives. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- LSY (7.10)–(7.13) for one pair of actual ordered input spectra.
The near row may be any larger truncation. The primitive is evaluated
on the full physical spectra and their full classical references. The
factor (Nρ) is the exact conversion of the physical row to the unfolded
shift. Only the inner collar requires detailed classical rigidity. -/
theorem exists_abs_truncatedCauchySelectedShift_sub_primitives_le {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ Ctail Cheight Cslope : ℝ, 0 < Ctail ∧ 0 < Cheight ∧ 0 < Cslope ∧
      ∀ {n : ℕ} (time cutoff : ℝ≥0) (origin lo hi : Fin n)
        (inner outer : ℕ) (sites : Finset (Fin n)) (r : ℝ)
        (x y a b : Fin n → ℝ) (W₀ D R B ω₁ κ ξ μ : ℝ),
      0 < time → time ≤ cutoff → (time:ℝ) ≤ r → 0 < inner → inner ≤ outer →
      0 ≤ W₀ → 0 ≤ D → 0 ≤ R → 0 ≤ B →
      let N := (n:ℝ)
      let mesh := N⁻¹
      let grid (j : Fin n) := ((j:ℝ)-(origin:ℝ))/N
      let near := Finset.univ.filter (fun j : Fin n => Nat.dist origin.val j.val ≤ outer)
      let p := truncatedCauchyLabelDensity time ρ cutoff
      let f := cutoffShiftPrimitive (fun u => scaledShiftCutoff r ((ρ:ℝ)*u))
        (truncatedCauchyLebesgueDensity time ρ cutoff)
      let sum := mesh*(∑ j ∈ near, (x j-y j)*p (grid j))
      let ζ := ∑ j : Fin n, ((f (x j)-f (a j))-(f (y j)-f (b j)))
      let X (j : Fin n) := (ρ:ℝ)*x j
      let Y (j : Fin n) := (ρ:ℝ)*y j
      let A (j : Fin n) := (ρ:ℝ)*a j
      let B' (j : Fin n) := (ρ:ℝ)*b j
      (time:ℝ) = N^(ω₁-1) → N^(ω₁+κ)/2 ≤ (inner:ℝ) →
      mesh*(inner:ℝ) ≤ r → 2*r ≤ mesh*(outer:ℝ) →
      Finset.Icc lo hi ⊆ sites → (∀ j ∉ sites, 2*r ≤ |grid j|) →
      Monotone x → Monotone y → Monotone a → Monotone b →
      (X lo ≤ -(2*r) ∧ A lo ≤ -(2*r) ∧ Y lo ≤ -(2*r) ∧ B' lo ≤ -(2*r)) →
      (2*r ≤ X hi ∧ 2*r ≤ A hi ∧ 2*r ≤ Y hi ∧ 2*r ≤ B' hi) →
      (∀ j ∈ near, |x j-y j| ≤ W₀*N^(ξ-1)) →
      (sites.card:ℝ) ≤ B*N^(ω₁+κ) →
      (∀ j ∈ sites, |X j-A j| ≤ D*N^(ξ-1) ∧ |Y j-B' j| ≤ D*N^(ξ-1) ∧
        |A j-grid j| ≤ D*N^(ξ-1) ∧ |B' j-grid j| ≤ D*N^(ξ-1)) →
      (∀ j ∈ sites, |A j-B' j| ≤ R*N^(-1-μ)) →
      |(N*(ρ:ℝ))*sum-ζ| ≤ 2*(ρ:ℝ)*Ctail*W₀*N^(ξ-κ)+
        (4*B*Cslope*D^2*N^(κ+2*ξ-ω₁)+B*Cheight*R*N^(κ-μ)) := by
  obtain ⟨Ctail,hCtail,hWindow⟩ := exists_abs_truncatedCauchyLabelWindow_sub_cutoff_le hρ
  obtain ⟨Cheight,Cslope,hCheight,hCslope,hSlope⟩ := exists_truncatedCauchyLabel_scaledCutoffSlope hρ
  refine ⟨Ctail,Cheight,Cslope,hCtail,hCheight,hCslope,?_⟩
  intro n time cutoff origin lo hi inner outer sites r x y a b W₀ D R B ω₁ κ ξ μ
    ht htc htr hInner hSize hW₀ hD hR hB N mesh grid near p f sum ζ X Y A B' hTime hInnerLo hInnerScale
    hOuterScale hSites hCutSites hx hy ha hb hLo hHi hAmp hCard hDisp hRefs
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt origin.isLt)
  have hρ' : 0 < (ρ:ℝ) := hρ
  have ht' : 0 < (time:ℝ) := ht
  have hr : 0 < r := ht'.trans_le htr
  have hMesh : 0 < mesh := inv_pos.mpr hN
  have hp : Continuous p := (contDiff_truncatedCauchyLabelDensity ht hρ (ht.trans_le htc)).continuous
  let χ := scaledShiftCutoff r
  let G := cutoffShiftPrimitive χ p
  let smooth := mesh*(∑ j : Fin n, χ (grid j)*(x j-y j)*p (grid j))
  have hGrid (j : Fin n) :
      flatParticleGrid (0:ℝ) mesh j-flatParticleGrid 0 mesh origin = grid j := by
    unfold flatParticleGrid grid mesh
    rw [div_eq_mul_inv]
    ring
  have hAbs (j : Fin n) : |grid j| = mesh*(Nat.dist origin.val j.val:ℝ) := by
    rw [← hGrid,abs_flatParticleGrid_sub 0 mesh hMesh.le,Nat.dist_comm]
  have hOne (j : Fin n) (hj : Nat.dist origin.val j.val ≤ inner) : χ (grid j) = 1 := by
    apply scaledShiftCutoff_eq_one hr
    rw [hAbs]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hMesh.le).trans hInnerScale
  have hZero (j : Fin n) (hj : outer < Nat.dist origin.val j.val) : χ (grid j) = 0 := by
    apply scaledShiftCutoff_eq_zero hr
    rw [hAbs]
    exact hOuterScale.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hMesh.le)
  have hTail := hWindow n time cutoff mesh (W₀*N^(ξ-1)) origin inner outer χ (fun j => x j-y j)
    ht htc hMesh (by positivity) hInner hSize (scaledShiftCutoff_mem_Icc r)
    (fun j hj => by simpa only [hGrid] using hOne j hj)
    (fun j hj => by simpa only [hGrid] using hZero j hj)
    (fun j hj => hAmp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  simp_rw [hGrid] at hTail
  have hTailScaled : (N*(ρ:ℝ))*|sum-smooth| ≤ 2*(ρ:ℝ)*Ctail*W₀*N^(ξ-κ) := by
    refine (mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ N*(ρ:ℝ))).trans ?_
    have hi : 0 < (inner:ℝ) := Nat.cast_pos.mpr hInner
    have hInv : (inner:ℝ)⁻¹ ≤ (N^(ω₁+κ)/2)⁻¹ :=
      inv_anti₀ (half_pos (Real.rpow_pos_of_pos hN _)) hInnerLo
    rw [hTime]
    unfold mesh
    calc
      _ = ((ρ:ℝ)*Ctail*W₀)*(N^ξ*N^ω₁)*(inner:ℝ)⁻¹ := by
        rw [Real.rpow_sub hN,Real.rpow_sub hN,Real.rpow_one]
        field_simp [hN.ne',hi.ne'] <;> ring
      _ ≤ ((ρ:ℝ)*Ctail*W₀)*(N^ξ*N^ω₁)*(N^(ω₁+κ)/2)⁻¹ :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hN]
        have hPow : N^(ξ+ω₁)/N^(ω₁+κ) = N^(ξ-κ) := by
          rw [← Real.rpow_sub hN]
          congr 1
          ring
        rw [show ((ρ:ℝ)*Ctail*W₀)*N^(ξ+ω₁)*(N^(ω₁+κ)/2)⁻¹ =
          (2*(ρ:ℝ)*Ctail*W₀)*(N^(ξ+ω₁)/N^(ω₁+κ)) by field_simp <;> ring,hPow]
  obtain ⟨hHeight,hLip⟩ := hSlope time cutoff r ht htc htr
  let lip := Real.toNNReal (Cslope/(time:ℝ)^2)
  have hLipP : (lip:ℝ) ≤ Cslope/(N^(ω₁-1))^2 := by
    rw [show (lip:ℝ) = Cslope/(time:ℝ)^2 from Real.coe_toNNReal _ (by positivity),hTime]
  have hPrim := abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le_power sites
    (contDiff_scaledShiftCutoff r).continuous hp hLip X Y A B' grid hN hB hD hR hCheight.le
    hCard hLipP (fun j _ => by rw [← hTime]; exact hHeight (grid j)) hDisp hRefs
  have hF (v : ℝ) : f v = G ((ρ:ℝ)*v) :=
    (cutoffShiftPrimitive_truncatedCauchyLabelDensity_eq_physical hρ χ v).symm
  have hZeta : ζ = ∑ j ∈ sites, ((G (X j)-G (A j))-(G (Y j)-G (B' j))) := by
    unfold ζ
    simp_rw [hF]
    rw [Finset.sum_sub_distrib,
      sum_scaledCutoffShiftPrimitive_sub_eq_of_ordered_collars sites hp hr hSites
        (fun i j hij => mul_le_mul_of_nonneg_left (hx hij) hρ'.le)
        (fun i j hij => mul_le_mul_of_nonneg_left (ha hij) hρ'.le) ⟨hLo.1,hLo.2.1⟩ ⟨hHi.1,hHi.2.1⟩,
      sum_scaledCutoffShiftPrimitive_sub_eq_of_ordered_collars sites hp hr hSites
        (fun i j hij => mul_le_mul_of_nonneg_left (hy hij) hρ'.le)
        (fun i j hij => mul_le_mul_of_nonneg_left (hb hij) hρ'.le) ⟨hLo.2.2.1,hLo.2.2.2⟩ ⟨hHi.2.2.1,hHi.2.2.2⟩,
      ← Finset.sum_sub_distrib]
  have hSmooth : (N*(ρ:ℝ))*smooth =
      ∑ j ∈ sites, (χ (grid j)*p (grid j))*(X j-Y j) := by
    unfold smooth mesh
    rw [show (N*(ρ:ℝ))*(N⁻¹*(∑ j : Fin n, χ (grid j)*(x j-y j)*p (grid j))) =
        (ρ:ℝ)*(∑ j : Fin n, χ (grid j)*(x j-y j)*p (grid j)) by field_simp [hN.ne']]
    rw [Finset.mul_sum]
    calc
      _ = ∑ j : Fin n, (χ (grid j)*p (grid j))*(X j-Y j) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold X Y
        ring
      _ = _ := (Finset.sum_subset (Finset.subset_univ sites) (fun j _ hj => by
        change scaledShiftCutoff r (grid j)*p (grid j)*(X j-Y j) = 0
        rw [scaledShiftCutoff_eq_zero hr (hCutSites j hj),zero_mul,zero_mul])).symm
  refine (abs_sub_le ((N*(ρ:ℝ))*sum) ((N*(ρ:ℝ))*smooth) ζ).trans ?_
  apply add_le_add
  · rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N*(ρ:ℝ))]
    exact hTailScaled
  · rw [hSmooth,hZeta,abs_sub_comm]
    exact hPrim

end LevyProbe
