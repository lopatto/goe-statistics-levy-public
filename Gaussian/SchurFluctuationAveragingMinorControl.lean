module

public import Gaussian.SchurFluctuationAveragingMixed

/-! Weighted diagonal and off-diagonal bounds survive finitely many deletions. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

private theorem resolventEntry_sub_delete_insert {n : ℕ} (y : UpperEntries n)
    (S : Finset (Fin n)) (j u v : Fin n) (hu : u ≠ j) (hv : v ≠ j)
    (E η : ℝ) (hη : 0 < η) :
    let R := fun k l => resolventEntry (zeroSites y S) k l E η
    R u v-resolventEntry (zeroSites y (insert j S)) u v E η =
      R u j*(R j j)⁻¹*R j v := by
  intro R
  let x := zeroSites y S
  have h := minorResolvent_apply_eq_sub x j ⟨u,hu⟩ ⟨v,hv⟩ E η hη
  rw [minorResolvent_apply_eq_padded x j _ _ E η hη.ne'] at h
  have hx : zeroSites x {j} = zeroSites y (insert j S) := zeroSites_singleton_after y S j
  rw [hx] at h
  change resolventEntry (zeroSites y (insert j S)) u v E η =
    R u v - R u j * (R j j)⁻¹ * R j v at h
  linear_combination -h

private theorem norm_ge_half_of_near {x y : ℂ} {w : ℝ}
    (hRaw : 3*w^2/4 ≤ ‖x‖) (hDiff : ‖y-x‖ ≤ w^2/4) :
    w^2/2 ≤ ‖y‖ := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel,norm_sub_rev] at h
  linarith only [hRaw,hDiff,h]

private theorem norm_off_upper_of_near {x y : ℂ} {a : ℝ}
    (hRaw : ‖x‖ ≤ a) (hDiff : ‖y-x‖ ≤ a) :
    ‖y‖ ≤ 2*a := by
  have h := norm_add_le (y-x) x
  rw [sub_add_cancel] at h
  linarith only [hRaw,hDiff,h]

/-- Relative to deterministic positive site scales, a bounded number of
additional deletions changes each retained entry only at the squared
off-diagonal scale. -/
theorem norm_resolventEntry_zeroSites_sub_le {n : ℕ} (y : UpperEntries n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {E η ϕ : ℝ} (hη : 0 < η) (hϕ : 0 ≤ ϕ)
    (hDiag : ∀ i, 3*(w i)^2/4 ≤ ‖resolventEntry y i i E η‖)
    (hOff : ∀ i j, i ≠ j → ‖resolventEntry y i j E η‖ ≤ ϕ*w i*w j)
    (m : ℕ) (hSmall₁ : 8*(m : ℝ)*ϕ ≤ 1) (hSmall₂ : 8*(m : ℝ)*ϕ^2 ≤ 1/4)
    (S : Finset (Fin n)) (hS : S.card ≤ m) :
    ∀ u ∉ S, ∀ v ∉ S,
      ‖resolventEntry (zeroSites y S) u v E η-resolventEntry y u v E η‖ ≤
        8*(S.card : ℝ)*ϕ^2*w u*w v := by
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro _ u _ v _
    have hx : zeroSites y ∅ = y := by
      funext k
      simp [zeroSites]
    simp [hx]
  | @insert j S hj ih =>
    intro hCard u hu v hv
    have hSuc : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj
    have hS : S.card ≤ m := by omega
    have huS : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
    have huj : u ≠ j := fun e => hu (e ▸ Finset.mem_insert_self _ _)
    have hvj : v ≠ j := fun e => hv (e ▸ Finset.mem_insert_self _ _)
    let R := fun u v => resolventEntry (zeroSites y S) u v E η
    have hSize : (S.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hS
    have hRate₂ : 8*(S.card : ℝ)*ϕ^2 ≤ 1/4 := by
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg _)).trans hSmall₂
    have hRate₁ : 8*(S.card : ℝ)*ϕ^2 ≤ ϕ := by
      have hBase := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 8)) hϕ).trans hSmall₁
      calc
        _ = (8*(S.card : ℝ)*ϕ)*ϕ := by ring
        _ ≤ 1*ϕ := mul_le_mul_of_nonneg_right hBase hϕ
        _ = _ := one_mul _
    have hJ : (w j)^2/2 ≤ ‖R j j‖ := by
      apply norm_ge_half_of_near (hDiag j)
      exact (ih hS j hj j hj).trans (by
        have h := mul_le_mul_of_nonneg_right hRate₂ (sq_nonneg (w j))
        nlinarith only [h])
    have hUpper (a b : Fin n) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
        ‖R a b‖ ≤ 2*ϕ*w a*w b := by
      have h := norm_off_upper_of_near (hOff a b hab)
        ((ih hS a ha b hb).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hRate₁ (hw a).le) (hw b).le)))
      exact h.trans_eq (by ring)
    have hStep :
        ‖resolventEntry (zeroSites y (insert j S)) u v E η-R u v‖ ≤ 8*ϕ^2*w u*w v := by
      rw [norm_sub_rev,resolventEntry_sub_delete_insert y S j u v huj hvj E η hη,
        norm_mul,norm_mul,norm_inv]
      have hwj := hw j
      have hwu := hw u
      have hwv := hw v
      have hi := inv_anti₀ (show 0 < (w j)^2/2 by positivity) hJ
      calc
        _ ≤ (2*ϕ*w u*w j)*((w j)^2/2)⁻¹*(2*ϕ*w j*w v) := by
          exact mul_le_mul (mul_le_mul (hUpper u j huS hj huj) hi (by positivity) (by positivity))
            (hUpper j v hj hvS hvj.symm) (by positivity) (by positivity)
        _ = _ := by field_simp [(hw j).ne']; ring
    have hTri := norm_add_le (resolventEntry (zeroSites y (insert j S)) u v E η-R u v)
      (R u v-resolventEntry y u v E η)
    rw [sub_add_sub_cancel] at hTri
    calc
      _ ≤ _ := hTri
      _ ≤ 8*ϕ^2*w u*w v + 8*(S.card : ℝ)*ϕ^2*w u*w v := add_le_add hStep (ih hS u huS v hvS)
      _ = _ := by rw [hSuc,Nat.cast_add,Nat.cast_one]; ring

/-- An arbitrary bounded mask preserves the normalized off-diagonal
correlation in the Schur coefficient. -/
theorem norm_excludedSchurCoefficient_corr_le {n : ℕ} (y : UpperEntries n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {E η ϕ : ℝ} (hη : 0 < η) (hϕ : 0 ≤ ϕ)
    (hDiag : ∀ i, 3*(w i)^2/4 ≤ ‖resolventEntry y i i E η‖)
    (hOff : ∀ i j, i ≠ j → ‖resolventEntry y i j E η‖ ≤ ϕ*w i*w j)
    (m : ℕ) (hSmall₁ : 8*(m : ℝ)*ϕ ≤ 1) (hSmall₂ : 8*(m : ℝ)*ϕ^2 ≤ 1/4)
    (i : Fin n) (S : Finset (Fin n)) (hS : (insert i S).card ≤ m)
    (j k : {a : Fin n // a ≠ i}) (hj : j.val ∉ S) (hk : k.val ∉ S) (hjk : j ≠ k) :
    let A := excludedSchurCoefficient y i S E η
    ‖A j k‖ ≤ (4*ϕ)*Real.sqrt (‖A j j‖*‖A k k‖) := by
  intro A
  let T := insert i S
  have hjT : j.val ∉ T := by simp [T,j.property,hj]
  have hkT : k.val ∉ T := by simp [T,k.property,hk]
  have hjk' : j.val ≠ k.val := fun e => hjk (Subtype.ext e)
  have hA {u v : {a : Fin n // a ≠ i}} (hu : u.val ∉ S) (hv : v.val ∉ S) :
      A u v = resolventEntry (zeroSites y T) u v E η := by
    simp [A,T,excludedSchurCoefficient,hu,hv]
  have hChange := norm_resolventEntry_zeroSites_sub_le y w hw hη hϕ
    hDiag hOff m hSmall₁ hSmall₂ T hS
  have hSize : (T.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hS
  have hRate₂ : 8*(T.card : ℝ)*ϕ^2 ≤ 1/4 := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg _)).trans hSmall₂
  have hRate₁ : 8*(T.card : ℝ)*ϕ^2 ≤ ϕ := by
    have hBase := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 8)) hϕ).trans hSmall₁
    calc
      _ = (8*(T.card : ℝ)*ϕ)*ϕ := by ring
      _ ≤ 1*ϕ := mul_le_mul_of_nonneg_right hBase hϕ
      _ = _ := one_mul _
  have hLower (j : {a : Fin n // a ≠ i}) (hj : j.val ∉ S) (hjT : j.val ∉ T) :
      (w j)^2/2 ≤ ‖A j j‖ := by
    rw [hA hj hj]
    apply norm_ge_half_of_near (hDiag j)
    exact (hChange j hjT j hjT).trans (by
      have h := mul_le_mul_of_nonneg_right hRate₂ (sq_nonneg (w j))
      nlinarith only [h])
  have hUpper : ‖A j k‖ ≤ 2*ϕ*w j*w k := by
    rw [hA hj hk]
    have h := norm_off_upper_of_near (hOff j k hjk')
      ((hChange j hjT k hkT).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRate₁ (hw j).le) (hw k).le))
    exact h.trans_eq (by ring)
  have hSqrt : w j*w k/2 ≤ Real.sqrt (‖A j j‖*‖A k k‖) := by
    have hwj := hw j.val
    have hwk := hw k.val
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    calc
      _ = ((w j)^2/2)*((w k)^2/2) := by ring
      _ ≤ _ := mul_le_mul (hLower j hj hjT) (hLower k hk hkT) (by positivity) (norm_nonneg _)
  exact hUpper.trans (by nlinarith only [mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ 4*ϕ by positivity)])

end LevyProbe
