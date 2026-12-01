module

public import Local.BulkBootstrapPoint
public import Local.BulkGridGeometry
public import Local.BulkGridProbability
public import Local.BulkGridTail

/-! The continuous bulk corridor follows from the one-point seed and transition. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The source's bulk seed and single downward step at fixed real energy. -/
def BulkPointwiseBootstrap {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (lo hi q H κ : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ n : ℕ in atTop,
    let μ := removedLaw p law n
    let N := (n : ℝ)
    let bad (E η : ℝ) := (bulkPointGood (n := n) p law E η κ)ᶜ
    let fail := C*Real.exp (-(Real.log n)^2/C)
    ∀ E ∈ Icc lo hi, μ.real (bad E H) ≤ fail ∧
      ∀ η η₀ : ℝ, N^(-q) ≤ η → η ≤ η₀ → η₀ ≤ H →
        η₀-η ≤ N^(-5 : ℝ) → μ.real (bad E η₀) ≤ N^(-20 : ℝ) →
        μ.real (bad E η \ bad E η₀) ≤ fail

private theorem norm_spectralSub_le (E E₀ η η₀ : ℝ) :
    ‖((E : ℂ)+Complex.I*(η : ℂ))-((E₀ : ℂ)+Complex.I*(η₀ : ℂ))‖ ≤
      |E-E₀|+|η-η₀| := by
  have h : ((E : ℂ)+Complex.I*(η : ℂ))-((E₀ : ℂ)+Complex.I*(η₀ : ℂ)) =
      ((E-E₀ : ℝ) : ℂ)+Complex.I*((η-η₀ : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] using
    norm_add_le (((E-E₀ : ℝ) : ℂ)) (Complex.I*((η-η₀ : ℝ) : ℂ))

/-- The exact source recurrence and the finite spectral mesh control the
whole bulk rectangle at the logarithm-squared failure scale. -/
theorem removalLocalLaw_of_bulkPointwiseBootstrap {α : ℝ} (hα : 1 < α) (hα₂ : α < 2)
    (p : Cutoffs α) (law : EntryLaw α) {lo hi q H κ : ℝ}
    (hlo : lo ≤ hi) (hq : 0 < q) (hq₁ : q < 1/2)
    (hH : 1 < H) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (seed : BulkPointwiseBootstrap p law lo hi q H κ) :
    RemovalLocalLaw p law (Icc lo hi) q H κ (fun _ => 30/(α-1)) := by
  obtain ⟨A,hA,hSeed⟩ := seed
  obtain ⟨L,hL⟩ := exists_nat_gt (max (max (hi-lo) H) 1)
  have hL₀ : 0 < L := Nat.cast_pos.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt hL))
  have hL_E : hi-lo ≤ (L : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hL.le)
  have hL_H : H ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hL.le)
  let C := max 5 (2*A)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 5).trans_le (le_max_left _ _)
  have hC₅ : 5 ≤ C := le_max_left _ _
  have hCA : 2*A ≤ C := le_max_right _ _
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (let μ := removedLaw p law n
       let N := (n : ℝ)
       let bad (E η : ℝ) := (bulkPointGood (n := n) p law E η κ)ᶜ
       let fail := A*Real.exp (-(Real.log n)^2/A)
       ∀ E ∈ Icc lo hi, μ.real (bad E H) ≤ fail ∧
       ∀ η η₀ : ℝ, N^(-q) ≤ η → η ≤ η₀ → η₀ ≤ H →
        η₀-η ≤ N^(-5 : ℝ) → μ.real (bad E η₀) ≤ N^(-20 : ℝ) →
        μ.real (bad E η \ bad E η₀) ≤ fail) ∧
      (let M := L*n^5
       let fail := A*Real.exp (-(Real.log n)^2/A)
       ((M : ℝ)+1)*fail ≤ (n : ℝ)^(-20 : ℝ) ∧
       ((M : ℝ)+1)^2*fail ≤ A*Real.exp (-(Real.log n)^2/(2*A))) ∧
      1 ≤ Real.log n :=
    hSeed.and ((eventually_bulk_grid_tail_budget hA L).and (hLog.eventually_ge_atTop 1))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hev
  refine ⟨C,hC,n₀,fun n hn hnpos => ?_⟩
  obtain ⟨hStep,hBudget,hlog⟩ := hn₀ n hn
  let N := (n : ℝ)
  let M := L*n^5
  let μ := removedLaw p law n
  let low := N^(-q)
  let E (a : Fin (M+1)) := intervalGridPoint lo hi M a
  let η (j : ℕ) := bulkMeshHeight low H M j
  let fail := A*Real.exp (-(Real.log n)^2/A)
  let bad (a : Fin (M+1)) (j : ℕ) := (bulkPointGood p law (E a) (η j) κ : Set (UpperEntries n))ᶜ
  let allBad : Set (UpperEntries n) := ⋃ a, ⋃ j ∈ Finset.range (M+1), bad a j
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hnpos
  have hN₀ : 0 < N := Nat.cast_pos.mpr hnpos
  have hlow : 0 < low := Real.rpow_pos_of_pos hN₀ _
  have hlH : low ≤ H := by
    have h := Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hq.le)
    rw [Real.rpow_zero] at h
    exact h.trans hH.le
  have hM : 0 < M := Nat.mul_pos hL₀ (pow_pos hnpos _)
  have hEm (a : Fin (M+1)) : E a ∈ Icc lo hi := intervalGridPoint_mem_Icc hlo hM a
  have hηm (j : ℕ) (hj : j ≤ M) : η j ∈ Icc low H := bulkMeshHeight_mem_Icc hlH hM hj
  have hfail : 0 ≤ fail := by dsimp [fail]; positivity
  have hmeshH : (H-low)/(M : ℝ) ≤ N^(-5 : ℝ) :=
    bulk_mesh_step_le hL₀ hnpos (by linarith only [hL_H, hlow])
  have hmeshE : (hi-lo)/(M : ℝ) ≤ N^(-5 : ℝ) :=
    bulk_mesh_step_le hL₀ hnpos hL_E
  have hAll : μ.real allBad ≤ C*Real.exp (-(Real.log n)^2/C) := by
    have hg := measureReal_bulkGridFailure_le (μ := μ) bad M hfail hBudget.1
      (fun a => by simpa only [bad, η, bulkMeshHeight_zero] using (hStep (E a) (hEm a)).1)
      (fun a j hj hprev => by
        have hd := bulkMeshHeight_succ low H M j
        have hp := (hStep (E a) (hEm a)).2 (η (j+1)) (η j)
          (hηm _ (by omega)).1 (by
            change bulkMeshHeight low H M (j+1) ≤ bulkMeshHeight low H M j
            rw [hd]
            exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hlH) (Nat.cast_nonneg M)))
          (hηm _ hj.le).2 (by
            change bulkMeshHeight low H M j-bulkMeshHeight low H M (j+1) ≤ _
            rw [hd]
            linarith only [hmeshH]) hprev
        exact hp)
    have hg' : μ.real allBad ≤ ((M : ℝ)+1)^2*fail := by
      simpa only [allBad, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pow_two] using hg
    refine (hg'.trans hBudget.2).trans ?_
    apply mul_le_mul (by linarith only [hCA,hA]) _ (Real.exp_nonneg _) hC.le
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hCA
  have hFine (x : UpperEntries n) (hx : x ∉ allBad) (e h : ℝ)
      (he : e ∈ Icc lo hi) (hh : h ∈ Icc low H) :
      ‖traceResolvent x e h-stieltjes α ((e : ℂ)+Complex.I*(h : ℂ))‖ ≤ C*N^(-κ) ∧
      ∀ i : Fin n, ‖diagonalResolvent x i e h‖ ≤ C*(Real.log n)^(30/(α-1)) := by
    obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le he hM
    obtain ⟨j,hj,hjNear⟩ := exists_bulkMeshHeight_dist_le hM hh
    have hG : x ∈ bulkPointGood p law (E a) (η j) κ := by
      by_contra hbad
      exact hx (mem_iUnion₂.2 ⟨a,j,
        mem_iUnion.2 ⟨Finset.mem_range.mpr (by omega),hbad⟩⟩)
    have hh₀ : 0 < h := hlow.trans_le hh.1
    have hy₀ : 0 < η j := hlow.trans_le (hηm j hj).1
    let z : ℂ := (e : ℂ)+Complex.I*(h : ℂ)
    let w : ℂ := (E a : ℂ)+Complex.I*(η j : ℂ)
    have hImz : z.im = h := by simp [z,Complex.mul_im]
    have hImw : w.im = η j := by simp [w,Complex.mul_im]
    have hDist : ‖z-w‖ ≤ 2*N^(-5 : ℝ) := by
      have hxE : |e-E a| ≤ N^(-5 : ℝ) := ha.trans hmeshE
      have hxY : |h-η j| ≤ N^(-5 : ℝ) := hjNear.trans hmeshH
      exact (norm_spectralSub_le e (E a) h (η j)).trans (by linarith only [hxE,hxY])
    have hDen : N^(-q-q) ≤ h*η j := by
      rw [show -q-q = -q+(-q) by ring, Real.rpow_add hN₀]
      exact mul_le_mul hh.1 (hηm j hj).1 hlow.le hh₀.le
    have hVar : ‖z-w‖/(h*η j) ≤ 2*N^(-κ) := by
      calc
        _ ≤ (2*N^(-5 : ℝ))/(N^(-q-q)) :=
          div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*N^(-5 : ℝ))
            (Real.rpow_pos_of_pos hN₀ _) hDen |>.trans' (div_le_div_of_nonneg_right hDist (by positivity))
        _ = 2*N^(-5-(-q-q) : ℝ) := by rw [mul_div_assoc, ← Real.rpow_sub hN₀]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hq₁,hκ₁])) (by norm_num)
    have hTrace := norm_traceResolvent_sub_spectral_le hnpos x e (E a) h (η j) hh₀ hy₀
    have hLimit := norm_stieltjes_sub_le (zero_lt_one.trans hα) hα₂ (hImz ▸ hh₀) (hImw ▸ hy₀)
    constructor
    · change ‖traceResolvent x e h-stieltjes α z‖ ≤ _
      have hL' : ‖stieltjes α w-stieltjes α z‖ ≤ 2*N^(-κ) := by
        rw [norm_sub_rev]
        have h := hLimit.trans (show ‖z-w‖/(z.im*w.im) ≤ 2*N^(-κ) by
          simpa only [hImz,hImw] using hVar)
        exact h
      have hT' : ‖traceResolvent x e h-traceResolvent x (E a) (η j)‖ ≤ 2*N^(-κ) :=
        hTrace.trans hVar
      have hOld : ‖traceResolvent x (E a) (η j)-stieltjes α w‖ ≤ N^(-κ) := hG.1
      have heq : traceResolvent x e h-stieltjes α z =
          (traceResolvent x e h-traceResolvent x (E a) (η j))+
          ((traceResolvent x (E a) (η j)-stieltjes α w)+(stieltjes α w-stieltjes α z)) := by abel
      rw [heq]
      have hT := (norm_add_le _ _).trans (add_le_add hT' ((norm_add_le _ _).trans (add_le_add hOld hL')))
      exact hT.trans (by nlinarith only [hC₅,Real.rpow_nonneg hN₀.le (-κ)])
    · intro i
      have hOld : ‖diagonalResolvent x i (E a) (η j)‖ ≤ (Real.log n)^(30/(α-1)) :=
        hG.2.1 i
      have hD := (norm_diagonalResolvent_sub_spectral_le x i e (E a) h (η j) hh₀ hy₀).trans hVar
      have hκPow : N^(-κ) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hκ.le)
      have hLog₁ : 1 ≤ (Real.log n)^(30/(α-1)) := Real.one_le_rpow hlog
        (div_nonneg (by norm_num) (sub_nonneg.mpr hα.le))
      have hTri := norm_add_le (diagonalResolvent x i e h-diagonalResolvent x i (E a) (η j))
        (diagonalResolvent x i (E a) (η j))
      rw [sub_add_cancel] at hTri
      exact hTri.trans (by nlinarith only [hD,hOld,hκPow,hLog₁,hC₅])
  constructor
  · refine (measureReal_mono ?_).trans hAll
    rintro x ⟨e,h,⟨he,_,hl,hh⟩,hbad⟩
    by_contra hx
    exact (not_lt_of_ge (hFine x hx e h he ⟨hl,hh⟩).1) hbad
  · refine (measureReal_mono ?_).trans hAll
    rintro x ⟨e,h,i,⟨he,_,hl,hh⟩,hbad⟩
    by_contra hx
    exact (not_lt_of_ge ((hFine x hx e h he ⟨hl,hh⟩).2 i)) hbad

end LevyProbe
