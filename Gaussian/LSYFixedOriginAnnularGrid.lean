module

public import Gaussian.LSYMixedGridAnnularBlock
public import Gaussian.TruncatedCauchyGridProfile

/-! The narrow flat grid and the broader classical comparison share the actual origin. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- The physical lattice centered at the integer origin is precisely the
flat grid used in the cutoff Cauchy smoothing, including its left offset. -/
theorem flatParticleGrid_fixedOrigin_eq {n : ℕ} (i₀ j : Fin n) (ρ : ℝ) :
    flatParticleGrid (-(i₀:ℝ)*((n:ℝ)*ρ)⁻¹) (((n:ℝ)*ρ)⁻¹) j =
      (((j:ℝ)-(i₀:ℝ))/(n:ℝ))/ρ := by
  simp only [flatParticleGrid,mul_inv_rev,div_eq_mul_inv]
  ring

/-- The full integer core plus jump halo lies in the signed classical grid
at the source powers. This includes the exact floor convention. -/
theorem eventually_lsy_annularNatDist_le_flat_window {ωA ωℓ ω₀ : ℝ}
    (hA : ωA < ω₀/2) (hℓ : ωℓ < ω₀/2) :
    ∀ᶠ n : ℕ in atTop, ∀ i₀ j : Fin n,
      Nat.dist j.val i₀.val ≤ ⌊(n:ℝ)^ωA⌋₊+⌊(n:ℝ)^ωℓ⌋₊ →
      |(j:ℝ)-(i₀:ℝ)| ≤ (n:ℝ)^(ω₀/2) := by
  filter_upwards [eventually_lsy_enlarged_annular_labels_le_grid
    (a:=1) (b:=1) hA hℓ] with n hRange
  intro i₀ j hj
  have hD : |(j:ℝ)-(i₀:ℝ)| = (Nat.dist j.val i₀.val:ℝ) := by
    simpa only [flatParticleGrid,one_mul,mul_one,zero_add] using
      abs_flatParticleGrid_sub (0:ℝ) 1 (by norm_num) j i₀
  rw [hD]
  have hNat : (Nat.dist j.val i₀.val:ℝ) ≤ (⌊(n:ℝ)^ωA⌋₊:ℝ)+(⌊(n:ℝ)^ωℓ⌋₊:ℝ) := by
    exact_mod_cast hj
  have ha := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) ωA)
  have hℓ' := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) ωℓ)
  exact hNat.trans ((add_le_add ha hℓ').trans (by simpa only [one_mul] using hRange))

/-- One enlarged tolerance simultaneously accommodates the native flat
mesh and the broader, potentially less dense classical reference. -/
theorem lsy_native_annular_and_broad_grid_bounds
    {n core ell : ℕ} (i₀ : Fin n) {lo hi : Fin n} {ρ ρlo D C R W : ℝ}
    (hρlo : 0 < ρlo) (hρ : ρlo ≤ ρ) (hD : 0 < D) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (γ z : Fin n → ℝ)
    (hNear : ∀ j : Fin n, Nat.dist j.val i₀.val ≤ core+ell →
      |(j:ℝ)-(i₀:ℝ)| ≤ W ∧ j ∈ Icc lo hi)
    (hClassical : ∀ j : Fin n, |(j:ℝ)-(i₀:ℝ)| ≤ W →
      |γ j-γ i₀-(((j:ℝ)-(i₀:ℝ))/(n:ℝ))/ρ| ≤ C/(n:ℝ))
    (hRigid : ∀ j ∈ Icc lo hi, |z j-(γ j-γ i₀)| ≤ R)
    (hSpacing : ∀ i ∈ Icc lo hi, ∀ j ∈ Icc lo hi, i ≤ j →
      ((j:ℝ)-(i:ℝ))/((n:ℝ)*D) ≤ γ j-γ i) :
    let mesh := ((n:ℝ)*ρ)⁻¹
    let origin := -(i₀:ℝ)*mesh
    let outerMesh := ((n:ℝ)*D)⁻¹
    let reference := fun j => γ j-γ i₀
    let δ := max 1 (D/ρlo)*(C/(n:ℝ)+R)
    (∀ i : Fin n, Nat.dist i.val i₀.val ≤ core →
      ∀ j : Fin n, Nat.dist i.val j.val ≤ ell → |z j-flatParticleGrid origin mesh j| ≤ δ) ∧
    (∀ j ∈ Icc lo hi, |z j-reference j| ≤ δ*(outerMesh/mesh)) ∧
    (∀ i ∈ Icc lo hi, ∀ j ∈ Icc lo hi,
      outerMesh*(Nat.dist i.val j.val:ℝ) ≤ |reference i-reference j|) := by
  intro mesh origin outerMesh reference δ
  have hρ₀ : 0 < ρ := hρlo.trans_le hρ
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hError : 0 ≤ C/(n:ℝ)+R := add_nonneg (div_nonneg hC hN.le) hR
  have hδ : C/(n:ℝ)+R ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_max_left (1:ℝ) (D/ρlo)) hError
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    have hD' : Nat.dist j.val i₀.val ≤ Nat.dist i.val i₀.val+Nat.dist i.val j.val := by
      unfold Nat.dist
      omega
    obtain ⟨hW,hI⟩ := hNear j (hD'.trans (add_le_add hi hj))
    rw [show flatParticleGrid origin mesh j = (((j:ℝ)-(i₀:ℝ))/(n:ℝ))/ρ from
      flatParticleGrid_fixedOrigin_eq i₀ j ρ]
    exact ((abs_sub_le _ (γ j-γ i₀) _).trans
      ((add_le_add (hRigid j hI) (hClassical j hW)).trans_eq (add_comm _ _))).trans hδ
  · intro j hj
    have hRatio : outerMesh/mesh = ρ/D := by
      unfold outerMesh mesh
      field_simp [hN.ne',hρ₀.ne',hD.ne']
    have hCoeff : 1 ≤ max 1 (D/ρlo)*(ρ/D) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hD).mpr
      rw [one_mul]
      calc
        D = (D/ρlo)*ρlo := (div_mul_cancel₀ _ hρlo.ne').symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) hρ hρlo.le (by positivity)
    have hScale : C/(n:ℝ)+R ≤ δ*(outerMesh/mesh) := by
      rw [hRatio,show δ*(ρ/D) =
        (max 1 (D/ρlo)*(ρ/D))*(C/(n:ℝ)+R) by unfold δ; ring]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff hError
    exact (hRigid j hj).trans ((le_add_of_nonneg_left (div_nonneg hC hN.le)).trans hScale)
  · intro i hi j hj
    have hId : (Nat.dist i.val j.val:ℝ) = |(j:ℝ)-(i:ℝ)| := by
      rw [Nat.dist_comm i.val j.val]
      symm
      simpa only [flatParticleGrid,one_mul,mul_one,zero_add] using
        abs_flatParticleGrid_sub (0:ℝ) 1 (by norm_num) j i
    rw [hId,show reference i-reference j = γ i-γ j by unfold reference; ring]
    rcases le_total i j with hij|hji
    · have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (γ i) (γ j)]
      exact (show outerMesh*((j:ℝ)-(i:ℝ)) = ((j:ℝ)-(i:ℝ))/((n:ℝ)*D) by
        unfold outerMesh; rw [div_eq_mul_inv,mul_comm]).le.trans ((hSpacing i hi j hj hij).trans (le_abs_self _))
    · have h : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast hji
      rw [abs_sub_comm (j:ℝ) (i:ℝ),abs_of_nonneg (sub_nonneg.mpr h)]
      exact (show outerMesh*((i:ℝ)-(j:ℝ)) = ((i:ℝ)-(j:ℝ))/((n:ℝ)*D) by
        unfold outerMesh; rw [div_eq_mul_inv,mul_comm]).le.trans ((hSpacing j hj i hi hji).trans (le_abs_self _))

end LevyProbe
