module

public import Reduction.Contracts
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Expanding the derivatives of the comparison test in coordinate directions. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- `l:jp`: the iterated Fréchet derivative expands into the ordered coordinate
derivatives used in the comparison estimate. -/
theorem iteratedFDeriv_apply_eq_sum_coordinateDerivative {m l : ℕ}
    (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (v : Fin l → Fin m → ℝ) :
    iteratedFDeriv ℝ l F x v =
      ∑ j : Fin l → Fin m, (∏ a, v a (j a)) * coordinateDerivative F j x := by
  classical
  let M := iteratedFDeriv ℝ l F x
  let e (i : Fin m) := (Pi.single i 1 : Fin m → ℝ)
  let g (a : Fin l) (i : Fin m) := v a i • e i
  have hsum (a : Fin l) : (∑ i, g a i) = v a := by
    funext i
    simp [Finset.sum_apply, g, e, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    _ = M (fun a => ∑ i, g a i) := by rw [show (fun a => ∑ i, g a i) = v from funext hsum]
    _ = ∑ j : Fin l → Fin m, M (fun a => g a (j a)) := M.toMultilinearMap.map_sum g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change M (fun a => v a (j a) • e (j a)) =
        (∏ a, v a (j a)) * coordinateDerivative F j x
      rw [M.map_smul_univ]
      rfl

/-- `l:jp`: a uniform coordinate derivative bound gives a uniform bound
on the full multilinear derivative in the product sup norm. -/
theorem norm_iteratedFDeriv_le_coordinateDerivative {m l : ℕ}
    (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j : Fin l → Fin m, |coordinateDerivative F j x| ≤ L) :
    ‖iteratedFDeriv ℝ l F x‖ ≤ (m : ℝ)^l * L := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) hL)
  intro v
  rw [iteratedFDeriv_apply_eq_sum_coordinateDerivative]
  have hm (j : Fin l → Fin m) :
      ‖(∏ a, v a (j a)) * coordinateDerivative F j x‖ ≤ L * ∏ a, ‖v a‖ := by
    rw [norm_mul, norm_prod, Real.norm_eq_abs (coordinateDerivative F j x), mul_comm]
    exact mul_le_mul (h j) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun a _ => norm_le_pi_norm (v a) (j a))) (by positivity) hL
  calc
    _ ≤ ∑ j : Fin l → Fin m, ‖(∏ a, v a (j a)) * coordinateDerivative F j x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin l → Fin m, L * ∏ a, ‖v a‖ := Finset.sum_le_sum fun j _ => hm j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

/-- `l:jp`: scalar line derivatives are iterated Fréchet derivatives evaluated
with every argument equal to the displacement. -/
theorem iteratedDeriv_affine_line {m j : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ j F) (x v : Fin m → ℝ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => F (x+s • v)) t =
      iteratedFDeriv ℝ j F (x+t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] (Fin m → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g (u : Fin m → ℝ) := F (x+u)
  have hg : ContDiff ℝ j g := hF.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv j (g ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg t le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j (fun u => F (x+u)) (t • v)
    (fun _ => (1 : ℝ) • v) = _
  rw [iteratedFDeriv_comp_add_left]
  simp only [one_smul]

/-- `l:jp`: uniform coordinate derivatives along a line give a quantitative
finite Taylor remainder for the comparison test. -/
theorem norm_affine_taylor_remainder {m n : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ (n+1 : ℕ) F) (x v : Fin m → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n+1) → Fin m,
      |coordinateDerivative F j (x+t • v)| ≤ L) :
    ‖F (x+v) - ∑ j ∈ Finset.range (n+1), (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j F x (fun _ => v)‖ ≤
      ((m : ℝ)^(n+1) * L) * ‖v‖^(n+1) / (n.factorial : ℝ) := by
  let g (t : ℝ) := F (x+t • v)
  have hg : ContDiff ℝ (n+1 : ℕ) g := by
    apply hF.comp
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hd (j : ℕ) (hj : j ≤ n+1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j g (Icc 0 1) t =
        iteratedFDeriv ℝ j F (x+t • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hg.of_le (by exact_mod_cast hj)).contDiffAt ht]
    exact iteratedDeriv_affine_line (hF.of_le (by exact_mod_cast hj)) x v t
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n+1) g (Icc 0 1) t‖ ≤ ((m : ℝ)^(n+1) * L) * ‖v‖^(n+1) := by
    rw [hd _ le_rfl t ht]
    have hOp := norm_iteratedFDeriv_le_coordinateDerivative F (x+t • v) hL (h t ht)
    calc
      _ ≤ ‖iteratedFDeriv ℝ (n+1) F (x+t • v)‖ * ∏ _ : Fin (n+1), ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ((m : ℝ)^(n+1) * L) * ∏ _ : Fin (n+1), ‖v‖ :=
        mul_le_mul_of_nonneg_right hOp (by positivity)
      _ = _ := by simp
  have hTaylor := taylor_mean_remainder_bound hg.contDiffOn
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hb
  have hpoly : taylorWithinEval g n (Icc 0 1) 0 1 =
      ∑ j ∈ Finset.range (n+1), (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j F x (fun _ => v) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j (Nat.le_of_lt (Finset.mem_range.mp hj)) 0 (by norm_num)]
    simp
  simpa only [hpoly, g, one_smul, sub_zero, one_pow, mul_one] using hTaylor

private theorem coordinateDerivative_succ_eq_fderiv_evaluation {m l : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ (l+1 : ℕ) F)
    (j : Fin (l+1) → Fin m) (x : Fin m → ℝ) :
    coordinateDerivative F j x =
      coordinateDerivative (fun y => fderiv ℝ F y (Pi.single (j (Fin.last l)) 1)) (Fin.init j) x := by
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single (j (Fin.last l)) 1 : Fin m → ℝ)
  have hDF : ContDiff ℝ l (fderiv ℝ F) :=
    hF.fderiv_right (by exact_mod_cast (show l+1 ≤ l+1 from le_rfl))
  unfold coordinateDerivative
  rw [iteratedFDeriv_succ_apply_right]
  change _ = iteratedFDeriv ℝ l (L ∘ fderiv ℝ F) x (fun a => Pi.single (Fin.init j a) 1)
  rw [L.iteratedFDeriv_comp_left hDF.contDiffAt le_rfl]
  rfl

private theorem append_eq_snoc_init {r l : ℕ} {X : Type*}
    (b : Fin r → X) (a : Fin (l+1) → X) :
    Fin.append b a = Fin.snoc (Fin.append b (Fin.init a)) (a (Fin.last l)) := by
  calc
    _ = Fin.append b (Fin.snoc (Fin.init a) (a (Fin.last l))) :=
      congrArg (Fin.append b) (Fin.snoc_init_self a).symm
    _ = Fin.append (Fin.append b (Fin.init a)) (Fin.cons (a (Fin.last l)) Fin.elim0) := by
      rw [Fin.snoc_eq_append, Fin.append_assoc]
      rfl
    _ = _ := (Fin.snoc_eq_append _ _).symm

/-- `l:jp`: adding directional coordinate derivatives concatenates the
ordered indices and preserves the original coordinate partial as a suffix. -/
theorem coordinateDerivative_comp_append {m l r : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ (r+l : ℕ) F) (a : Fin l → Fin m) (b : Fin r → Fin m) (x : Fin m → ℝ) :
    coordinateDerivative (fun y => coordinateDerivative F a y) b x =
      coordinateDerivative F (Fin.append b a) x := by
  induction l generalizing F with
  | zero =>
    have ha : a = Fin.elim0 := Subsingleton.elim ..
    simp [ha, coordinateDerivative, iteratedFDeriv_zero_apply]
  | succ l ih =>
    let u := (Pi.single (a (Fin.last l)) 1 : Fin m → ℝ)
    let L := ContinuousLinearMap.apply ℝ ℝ u
    let G (x : Fin m → ℝ) := (fderiv ℝ F x) u
    have hDF : ContDiff ℝ (r+l : ℕ) (fderiv ℝ F) := by
      apply hF.fderiv_right
      exact_mod_cast (show (r+l)+1 ≤ r+(l+1) by omega)
    have hG : ContDiff ℝ (r+l : ℕ) G := L.contDiff.comp hDF
    have hsmall : ContDiff ℝ (l+1 : ℕ) F :=
      hF.of_le (by exact_mod_cast Nat.le_add_left (l+1) r)
    have hf : (fun y => coordinateDerivative F a y) =
        fun y => coordinateDerivative G (Fin.init a) y :=
      funext (coordinateDerivative_succ_eq_fderiv_evaluation hsmall a)
    rw [hf, ih hG (Fin.init a)]
    have hs : Fin.append b a =
        Fin.snoc (Fin.append b (Fin.init a)) (a (Fin.last l)) := append_eq_snoc_init b a
    have hF' : ContDiff ℝ ((r+l)+1 : ℕ) F := hF
    have hl : (Fin.append b a) (Fin.last (r+l)) = a (Fin.last l) := by
      rw [hs]
      exact @Fin.snoc_last (r+l) (fun _ => Fin m) (a (Fin.last l)) (Fin.append b (Fin.init a))
    have hinit : Fin.init (n := r+l) (α := fun _ => Fin m)
        (Fin.append (m := r) (n := l+1) b a) = Fin.append b (Fin.init a) := by
      rw [hs, Fin.init_snoc]
    rw [coordinateDerivative_succ_eq_fderiv_evaluation hF'
      (Fin.append (m := r) (n := l+1) b a) x, hl, hinit]
    all_goals rfl

/-- `l:jp`: differentiating a coordinate partial consumes its order from
the available differentiability, and evaluating unit coordinates costs at most one. -/
theorem contDiff_coordinateDerivative_and_opNorm_le {m l r : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ (r+l : ℕ) F) (j : Fin l → Fin m) :
    ContDiff ℝ r (fun x => coordinateDerivative F j x) ∧
      ∀ x, ‖iteratedFDeriv ℝ r (fun u => coordinateDerivative F j u) x‖ ≤
        ‖iteratedFDeriv ℝ (r+l) F x‖ := by
  induction l generalizing F with
  | zero =>
    simpa [coordinateDerivative, iteratedFDeriv_zero_apply] using
      And.intro (show ContDiff ℝ r F from hF) (fun x => le_rfl (a := ‖iteratedFDeriv ℝ r F x‖))
  | succ l ih =>
    let u := (Pi.single (j (Fin.last l)) 1 : Fin m → ℝ)
    let L := ContinuousLinearMap.apply ℝ ℝ u
    let G (x : Fin m → ℝ) := (fderiv ℝ F x) u
    have hDF : ContDiff ℝ (r+l : ℕ) (fderiv ℝ F) := by
      apply hF.fderiv_right
      exact_mod_cast (show (r+l)+1 ≤ r+(l+1) by omega)
    have hG : ContDiff ℝ (r+l : ℕ) G := L.contDiff.comp hDF
    have heq : (fun x => coordinateDerivative F j x) =
        fun x => coordinateDerivative G (Fin.init j) x := by
      funext x
      unfold coordinateDerivative
      rw [iteratedFDeriv_succ_apply_right, show G = L ∘ fderiv ℝ F from rfl,
        L.iteratedFDeriv_comp_left hDF.contDiffAt (by exact_mod_cast Nat.le_add_left l r)]
      rfl
    obtain ⟨hd, hb⟩ := ih hG (Fin.init j)
    rw [heq]
    refine ⟨hd, fun x => (hb x).trans ?_⟩
    have hnorm := norm_iteratedFDeriv_clm_apply_const (c := u) (n := r+l)
      hDF.contDiffAt (x := x) le_rfl
    have hu : ‖u‖ ≤ 1 := by simp [u, Pi.norm_single]
    calc
      _ ≤ ‖u‖ * ‖iteratedFDeriv ℝ (r+l) (fderiv ℝ F) x‖ := hnorm
      _ ≤ ‖iteratedFDeriv ℝ (r+l) (fderiv ℝ F) x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hu
      _ = _ := by rw [norm_iteratedFDeriv_fderiv]; rfl

/-- `l:jp`: the mixed-partial Taylor polynomial and remainder, with
constants independent of the order of the fixed coordinate partial. -/
theorem norm_coordinateDerivative_taylor_remainder {m l n : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ (n+1+l : ℕ) F) (a : Fin l → Fin m) (x v : Fin m → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n+1) → Fin m,
      |coordinateDerivative F (Fin.append j a) (x+t • v)| ≤ L) :
    ‖coordinateDerivative F a (x+v) -
      ∑ j ∈ Finset.range (n+1), (j.factorial : ℝ)⁻¹ *
        ∑ b : Fin j → Fin m, (∏ i, v (b i)) * coordinateDerivative F (Fin.append b a) x‖ ≤
      ((m : ℝ)^(n+1)*L) * ‖v‖^(n+1)/(n.factorial : ℝ) := by
  let G (y : Fin m → ℝ) := coordinateDerivative F a y
  have hg : ContDiff ℝ (n+1 : ℕ) G :=
    (contDiff_coordinateDerivative_and_opNorm_le hF a).1
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin (n+1) → Fin m) :
      |coordinateDerivative G j (x+t • v)| ≤ L := by
    unfold G
    rw [coordinateDerivative_comp_append hF a j]
    exact h t ht j
  have hp := norm_affine_taylor_remainder hg x v hL hG
  have heq : (∑ j ∈ Finset.range (n+1), (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j G x (fun _ => v)) =
      ∑ j ∈ Finset.range (n+1), (j.factorial : ℝ)⁻¹ *
        ∑ b : Fin j → Fin m, (∏ i, v (b i)) * coordinateDerivative F (Fin.append b a) x := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedFDeriv_apply_eq_sum_coordinateDerivative]
    have hj' : ContDiff ℝ (j+l : ℕ) F :=
      hF.of_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt (Finset.mem_range.mp hj)) l)
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [show coordinateDerivative G b x = coordinateDerivative F (Fin.append b a) x from
      coordinateDerivative_comp_append hj' a b x]
  rw [heq] at hp
  exact hp

end LevyProbe
