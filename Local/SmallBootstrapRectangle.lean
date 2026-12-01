module

public import Local.BulkGridGeometry
public import Local.BulkGridProbability
public import Local.BulkGridTail
public import Local.BulkSpectralVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Extend the original near-zero pointwise trace and diagonal bounds to the rectangle. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- Common probability estimates on the original small-energy spectral rectangle. -/
def SmallRemovalRectangleBounds {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    (K : Set ℝ) (q height rate : ℝ) : Prop :=
  ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    (removedLawAtCutoff p law n).real {x |
      ∃ E η, InRectangle K ((n : ℝ)^(-q)) height E η ∧
        C*(n : ℝ)^(-rate) < ‖traceResolvent x E η - stieltjes α ((E : ℂ) + Complex.I*(η : ℂ))‖} ≤
      C*Real.exp (-(Real.log n)^2/C) ∧
    (removedLawAtCutoff p law n).real {x |
      ∃ E η i, InRectangle K ((n : ℝ)^(-q)) height E η ∧
        C*(Real.log n)^C < ‖diagonalResolvent x i E η‖} ≤ C*Real.exp (-(Real.log n)^2/C)

/-- The small-energy parameters give the same model and rectangular estimates. -/
theorem smallRemovalRectangleBounds_project {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (K : Set ℝ) (q height rate : ℝ) :
    SmallRemovalRectangleBounds p.toRemovalCutoff law K q height rate ↔
      RemovalLocalLaw p law K q height rate id :=
  Iff.rfl

/-- `localsmallalpha`: pointwise bounds at a common cutoff extend to the full
rectangle via the polynomial spectral net and the two resolvent estimates. -/
theorem smallRemovalRectangleBounds_of_smallPointwise {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) {lo hi q H κ : ℝ}
    (hlo : lo ≤ hi) (hq : 0 < q) (hq₁ : q ≤ 1/2) (hH : 0 < H) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1)
    (pointwise : ∃ A > 0, ∀ᶠ n : ℕ in atTop,
      ∀ E ∈ Icc lo hi, ∀ η ∈ Icc ((n:ℝ)^(-q)) H,
        (removedLawAtCutoff p law n).real {x | A*(n:ℝ)^(-κ) <
            ‖traceResolvent x E η-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖} ≤ A*Real.exp (-(Real.log n)^2/A) ∧
        (removedLawAtCutoff p law n).real {x | ∃ i : Fin n,
            A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤ A*Real.exp (-(Real.log n)^2/A)) :
    SmallRemovalRectangleBounds p law (Icc lo hi) q H κ := by
  obtain ⟨A,hA,hPoint⟩ := pointwise
  obtain ⟨L,hL⟩ := exists_nat_gt (max (max (hi-lo) H) 1)
  have hL₀ : 0 < L := Nat.cast_pos.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt hL))
  have hLE : hi-lo ≤ (L:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hL.le)
  have hLH : H ≤ (L:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hL.le)
  let B := 2*A
  let C := 4+2*B
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hCA : A+4 ≤ C := by dsimp [B,C]; linarith
  have hCB : 2*B ≤ C := by dsimp [C]; linarith
  have hFloor := ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).eventually_lt_const hH
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hPoint.and ((eventually_bulk_grid_tail_budget hB L).and (hFloor.and hLog)))
  refine ⟨C,hC,n₀,fun n hn hnpos => ?_⟩
  obtain ⟨hPt,hBudget,hLast,hlog⟩ := hn₀ n hn
  let N := (n:ℝ)
  let M := L*n^5
  let low := N^(-q)
  let μ := removedLawAtCutoff p law n
  let E (i : Fin (M+1)) := intervalGridPoint lo hi M i
  let η (j : ℕ) := bulkMeshHeight low H M j
  let badT (e h : ℝ) : Set (UpperEntries n) := {x | A*N^(-κ) <
        ‖traceResolvent x e h-stieltjes α ((e:ℂ)+Complex.I*(h:ℂ))‖}
  let badD (e h : ℝ) : Set (UpperEntries n) := {x | ∃ i,
        A*(Real.log n)^A < ‖diagonalResolvent x i e h‖}
  let bad (i : Fin (M+1)) (j : ℕ) := badT (E i) (η j)∪badD (E i) (η j)
  let U := ⋃ i, ⋃ j ∈ Finset.range (M+1), bad i j
  let fail := B*Real.exp (-(Real.log n)^2/B)
  have hN : 0 < N := Nat.cast_pos.mpr hnpos
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hnpos
  have hM : 0 < M := Nat.mul_pos hL₀ (pow_pos hnpos _)
  have hlow : 0 < low := Real.rpow_pos_of_pos hN _
  have hηm (j : ℕ) (hj : j ≤ M) : η j ∈ Icc low H := bulkMeshHeight_mem_Icc hLast.le hM hj
  have hEm (i : Fin (M+1)) : E i ∈ Icc lo hi := intervalGridPoint_mem_Icc hlo hM i
  have hBoth (i : Fin (M+1)) (j : ℕ) (hj : j ≤ M) : μ.real (bad i j) ≤ fail := by
    have h := hPt (E i) (hEm i) (η j) (hηm j hj)
    have hAB : A ≤ B := by unfold B; linarith
    have hf : Real.exp (-(Real.log n)^2/A) ≤ Real.exp (-(Real.log n)^2/B) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hA hAB
    calc
      _ ≤ μ.real (badT (E i) (η j))+μ.real (badD (E i) (η j)) := measureReal_union_le _ _
      _ ≤ A*Real.exp (-(Real.log n)^2/A)+A*Real.exp (-(Real.log n)^2/A) := add_le_add h.1 h.2
      _ = B*Real.exp (-(Real.log n)^2/A) := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf hB.le
  have hU : μ.real U ≤ C*Real.exp (-(Real.log n)^2/C) := by
    have h := measureReal_bulkGridFailure_le (μ := μ) bad M (show 0 ≤ fail by unfold fail; positivity)
      hBudget.1 (fun i => hBoth i 0 (Nat.zero_le _)) (fun i j hj _ =>
        (measureReal_mono diff_subset).trans (hBoth i (j+1) (by omega)))
    have h' : μ.real U ≤ ((M:ℝ)+1)^2*fail := by
      simpa only [U,Fintype.card_fin,Nat.cast_add,Nat.cast_one,pow_two] using h
    refine (h'.trans hBudget.2).trans ?_
    have hBC : B ≤ C := by linarith only [hCB,hB]
    apply mul_le_mul hBC _ (Real.exp_nonneg _) hC.le
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hCB
  have hGood (x : UpperEntries n) (hx : x ∉ U) (e h : ℝ) (he : e ∈ Icc lo hi) (hh : h ∈ Icc low H) :
      ‖traceResolvent x e h-stieltjes α ((e:ℂ)+Complex.I*(h:ℂ))‖ ≤ C*N^(-κ) ∧
      ∀ i : Fin n, ‖diagonalResolvent x i e h‖ ≤ C*(Real.log n)^C := by
    obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le he hM
    obtain ⟨j,hj,hj'⟩ := exists_bulkMeshHeight_dist_le hM hh
    have hNearE := ha.trans (bulk_mesh_step_le hL₀ hnpos hLE)
    have hNearH := hj'.trans (bulk_mesh_step_le hL₀ hnpos (show H-low ≤ L by linarith only [hLH,hlow]))
    have hub : x ∉ bad a j := by
      intro hx'
      exact hx (mem_iUnion₂.2 ⟨a,j,mem_iUnion.2 ⟨Finset.mem_range.mpr (by omega),hx'⟩⟩)
    let z : ℂ := (e:ℂ)+Complex.I*(h:ℂ)
    let w : ℂ := (E a:ℂ)+Complex.I*(η j:ℂ)
    have hz : z.im = h := by simp [z,Complex.mul_im]
    have hw : w.im = η j := by simp [w,Complex.mul_im]
    have h₀ := hlow.trans_le hh.1
    have hy₀ := hlow.trans_le (hηm j hj).1
    have hNorm : ‖z-w‖ ≤ 2*N^(-5:ℝ) := by
      have heq : z-w = ((e-E a:ℝ):ℂ)+Complex.I*((h-η j:ℝ):ℂ) := by dsimp [z,w]; push_cast; ring
      rw [heq]
      have h := norm_add_le (((e-E a:ℝ):ℂ)) (Complex.I*((h-η j:ℝ):ℂ))
      simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul] at h
      exact h.trans (by linarith only [hNearE,hNearH])
    have hDen : N^(-q-q) ≤ h*η j := by
      rw [show -q-q = -q+(-q) by ring,Real.rpow_add hN]
      exact mul_le_mul hh.1 (hηm j hj).1 hlow.le h₀.le
    have hVar : ‖z-w‖/(h*η j) ≤ 2*N^(-κ) := by
      calc
        _ ≤ (2*N^(-5:ℝ))/(N^(-q-q)) :=
          (div_le_div_of_nonneg_right hNorm (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hDen)
        _ = 2*N^(-5-(-q-q):ℝ) := by rw [mul_div_assoc,← Real.rpow_sub hN]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) (by norm_num)
    have hTrace := (norm_traceResolvent_sub_spectral_le hnpos x e (E a) h (η j) h₀ hy₀).trans hVar
    have hLim : ‖stieltjes α z-stieltjes α w‖ ≤ 2*N^(-κ) :=
      (norm_stieltjes_sub_le hα.1 hα.2 (hz ▸ h₀) (hw ▸ hy₀)).trans (by rwa [hz,hw])
    have hT : ‖traceResolvent x (E a) (η j)-stieltjes α w‖ ≤ A*N^(-κ) :=
      le_of_not_gt (fun ht => hub (Or.inl ht))
    constructor
    · have hleft := norm_add_le (traceResolvent x e h-traceResolvent x (E a) (η j))
        (traceResolvent x (E a) (η j)-stieltjes α w)
      rw [sub_add_sub_cancel] at hleft
      have hright := norm_sub_le (traceResolvent x e h-stieltjes α w) (stieltjes α z-stieltjes α w)
      rw [sub_sub_sub_cancel_right] at hright
      change ‖traceResolvent x e h-stieltjes α z‖ ≤ _
      linarith only [hleft,hright,hT,hTrace,hLim,
        mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hN.le (-κ))]
    · intro i
      have hD : ‖diagonalResolvent x i (E a) (η j)‖ ≤ A*(Real.log n)^A :=
        le_of_not_gt (fun hd => hub (Or.inr ⟨i,hd⟩))
      have hMove := (norm_diagonalResolvent_sub_spectral_le x i e (E a) h (η j) h₀ hy₀).trans hVar
      have hStep := norm_add_le (diagonalResolvent x i e h-diagonalResolvent x i (E a) (η j))
        (diagonalResolvent x i (E a) (η j))
      rw [sub_add_cancel] at hStep
      have hNκ : N^(-κ) ≤ 1 := by
        have he : -κ ≤ 0 := neg_nonpos.mpr hκ₀
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁ he
      have hlogR : 1 ≤ Real.log (n:ℝ) := hlog
      have hPow := Real.rpow_le_rpow_of_exponent_le hlogR (show A ≤ C by linarith)
      have hLogC : 1 ≤ (Real.log n)^C := Real.one_le_rpow hlogR hC.le
      have hD' := mul_le_mul_of_nonneg_left hPow hA.le
      have hC' := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (zero_le_one.trans hlogR) C)
      nlinarith only [hD,hMove,hStep,hNκ,hD',hLogC,hC']
  constructor
  · refine (measureReal_mono (fun x hx => ?_)).trans hU
    rcases hx with ⟨e,h,hr,ht⟩
    by_contra hOff
    exact (not_lt_of_ge (hGood x hOff e h hr.1 ⟨hr.2.2.1,hr.2.2.2⟩).1) ht
  · refine (measureReal_mono (fun x hx => ?_)).trans hU
    rcases hx with ⟨e,h,i,hr,ht⟩
    by_contra hOff
    exact (not_lt_of_ge ((hGood x hOff e h hr.1 ⟨hr.2.2.1,hr.2.2.2⟩).2 i)) ht

theorem removalLocalLaw_of_smallPointwise {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) {lo hi q H κ : ℝ}
    (hlo : lo ≤ hi) (hq : 0 < q) (hq₁ : q ≤ 1/2) (hH : 0 < H) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1)
    (pointwise : ∃ A > 0, ∀ᶠ n : ℕ in atTop,
      ∀ E ∈ Icc lo hi, ∀ η ∈ Icc ((n:ℝ)^(-q)) H,
        (removedLaw p law n).real {x | A*(n:ℝ)^(-κ) <
            ‖traceResolvent x E η-stieltjes α ((E:ℂ)+Complex.I*(η:ℂ))‖} ≤ A*Real.exp (-(Real.log n)^2/A) ∧
        (removedLaw p law n).real {x | ∃ i : Fin n,
            A*(Real.log n)^A < ‖diagonalResolvent x i E η‖} ≤ A*Real.exp (-(Real.log n)^2/A)) :
    RemovalLocalLaw p law (Icc lo hi) q H κ id := by
  apply (smallRemovalRectangleBounds_project p law (Icc lo hi) q H κ).mp
  apply smallRemovalRectangleBounds_of_smallPointwise hα p.toRemovalCutoff law hlo hq hq₁ hH hκ₀ hκ
  simpa only [removedLawAtCutoff_project] using pointwise

end LevyProbe
