module

public import Gaussian.SchurFluctuationAveragingTraceMoment
import Gaussian.CharacteristicVariation
public import Local.BulkGridGeometry
public import Comparison.UniformGrid
import Local.BulkSpectralVariation

/-! Transfer finite spectral-grid probabilities to a simultaneous bound on the
full spectral rectangle. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem norm_traceResponse_sub_le {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s E E' η η' : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hη' : 0 < η') :
    ‖(traceResolvent y E η-freeStieltjes u s E η)-
      (traceResolvent y E' η'-freeStieltjes u s E' η')‖ ≤
        2*(|E-E'|+|η-η'|)/(η*η') := by
  let z : ℂ := ((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))
  have hz : ‖z‖ ≤ |E-E'|+|η-η'| := by
    have h : z = ((E-E' : ℝ) : ℂ)+Complex.I*((η-η' : ℝ) : ℂ) := by
      dsimp [z]
      push_cast
      ring
    rw [h]
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul] using
      norm_add_le (((E-E' : ℝ) : ℂ)) (Complex.I*((η-η' : ℝ) : ℂ))
  have hT := norm_traceResolvent_sub_spectral_le hn y E E' η η' hη hη'
  have hF := norm_freeStieltjes_sub_spectral_le hn u hs E E' η η' hη hη'
  rw [mul_comm (η : ℂ) Complex.I,mul_comm (η' : ℂ) Complex.I] at hF
  change ‖traceResolvent y E η-traceResolvent y E' η'‖ ≤ ‖z‖/(η*η') at hT
  change ‖freeStieltjes u s E η-freeStieltjes u s E' η'‖ ≤ ‖z‖/(η*η') at hF
  rw [show (traceResolvent y E η-freeStieltjes u s E η)-
      (traceResolvent y E' η'-freeStieltjes u s E' η') =
      (traceResolvent y E η-traceResolvent y E' η')-
      (freeStieltjes u s E η-freeStieltjes u s E' η') by abel]
  refine (norm_sub_le _ _).trans ((add_le_add hT hF).trans ?_)
  rw [← add_div,← two_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity)

/-- The microscopic error normalized by `n*η` transfers to a nearby grid
point with an additive deterministic error. -/
theorem normalized_traceResponse_le_of_near {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E E' η η' : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hη' : 0 < η') :
    (n : ℝ)*η*‖traceResolvent y E η-freeStieltjes u s E η‖ ≤
      (n : ℝ)*η'*‖traceResolvent y E' η'-freeStieltjes u s E' η'‖ +
      2*(n : ℝ)*(|E-E'|+2*|η-η'|)/η' := by
  let N := (n : ℝ)
  let d := traceResolvent y E η-freeStieltjes u s E η
  let d' := traceResolvent y E' η'-freeStieltjes u s E' η'
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hD : ‖d-d'‖ ≤ 2*(|E-E'|+|η-η'|)/(η*η') :=
    norm_traceResponse_sub_le hn u y hs hη hη'
  have hIm : 0 ≤ (freeStieltjes u s E' η').im :=
    (freeStieltjes_isSubordination hn u (E := E') hs hη').1.le
  have hD' : ‖d'‖ ≤ 2*η'⁻¹ := (norm_sub_le _ _).trans
    ((add_le_add (norm_traceResolvent_le_inv_height hn y E' η' hη')
      (norm_freeStieltjes_diagonal_le_inv_height hn u hDiag hs hη' hIm)).trans_eq (by ring))
  have hTri := norm_add_le (d-d') d'
  rw [sub_add_cancel] at hTri
  change N*η*‖d‖ ≤ N*η'*‖d'‖+_
  calc
    _ ≤ (N*η)*‖d'‖+(N*η)*‖d-d'‖ := by
      rw [← mul_add,add_comm ‖d'‖]
      exact mul_le_mul_of_nonneg_left hTri (by positivity)
    _ ≤ (N*η')*‖d'‖+N*|η-η'| *(2*η'⁻¹)+(N*η)*(2*(|E-E'|+|η-η'|)/(η*η')) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
      have hHeight := le_abs_self (η-η')
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHeight hN.le) (norm_nonneg d')
      calc
        _ = (N*η')*‖d'‖ + N*(η-η')*‖d'‖ := by ring
        _ ≤ (N*η')*‖d'‖+N*|η-η'| *‖d'‖ := add_le_add le_rfl h
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hD' (by positivity))
    _ = _ := by field_simp [hη.ne',hη'.ne']; ring

/-- For `universalityperturbation2`, pointwise trace tails on the native
spectral grid control one simultaneous continuum failure event. -/
theorem measureReal_traceResponse_uniform_le_of_mesh {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    {s E₀ r floor H t P : ℝ} (hs : 0 ≤ s) (hr : r ≤ 1)
    (hFloor : (n : ℝ)⁻¹ ≤ floor) (hFloorH : floor ≤ H) (hH : H ≤ 1) :
    let M := n^5
    let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
    let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
    (∀ a k, μ.real {y | t/((n : ℝ)*η k) <
      ‖traceResolvent y (E a) (η k)-freeStieltjes u s (E a) (η k)‖} ≤ P) →
    μ.real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2), ∃ η ∈ Icc floor H,
      (t+6)/((n : ℝ)*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ≤
      (((M : ℝ)+1)^2)*P := by
  intro M Em Ym hPoint
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr hn)
  have hM : 0 < M := pow_pos hn _
  have hFloor₀ : 0 < floor := (inv_pos.mpr hN).trans_le hFloor
  let bad (a k : Fin (M+1)) : Set (UpperEntries n) :=
    {y | t/(N*Ym k) < ‖traceResolvent y (Em a) (Ym k)-freeStieltjes u s (Em a) (Ym k)‖}
  have hSub : {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2), ∃ η ∈ Icc floor H,
      (t+6)/(N*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ⊆ ⋃ a, ⋃ k, bad a k := by
    intro y hy
    obtain ⟨E,hE,η,hη,hy⟩ := hy
    obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le hE hM
    obtain ⟨j,hj,hjNear⟩ := exists_bulkMeshHeight_dist_le hM hη
    let k : Fin (M+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    let E' := Em a
    let η' := Ym k
    have hη₀ : 0 < η := hFloor₀.trans_le hη.1
    have hyv := (bulkMeshHeight_mem_Icc hFloorH hM hj).1
    change floor ≤ η' at hyv
    have hη'₀ : 0 < η' := hFloor₀.trans_le hyv
    have hDenom : (M : ℝ) ≥ N^2 := by
      change ((n^5 : ℕ) : ℝ) ≥ N^2
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hN₁ (by norm_num)
    have hMesh {width : ℝ} (hw : width ≤ 1) : width/(M : ℝ) ≤ N⁻¹*N⁻¹ := by
      calc
        _ ≤ 1/(M : ℝ) := div_le_div_of_nonneg_right hw (by positivity)
        _ ≤ (N^2)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (by positivity) hDenom
        _ = _ := by rw [← inv_pow,pow_two]
    have hE' : |E-E'| ≤ N⁻¹*N⁻¹ := ha.trans (hMesh (by linarith only [hr]))
    have hη' : |η-η'| ≤ N⁻¹*N⁻¹ := hjNear.trans (hMesh (by linarith only [hH,hFloor₀]))
    have hError : 2*N*(|E-E'|+2*|η-η'|)/η' ≤ 6 := by
      apply (div_le_iff₀ hη'₀).2
      have hSmall : N*(N⁻¹*N⁻¹) ≤ η' := by
        rw [← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
        exact hFloor.trans hyv
      have hDiff : |E-E'|+2*|η-η'| ≤ 3*(N⁻¹*N⁻¹) := by linarith only [hE',hη']
      nlinarith only [mul_le_mul_of_nonneg_left hDiff hN.le,hSmall]
    have hy' := (div_lt_iff₀ (mul_pos hN hη₀)).1 hy
    have hNorm := (normalized_traceResponse_le_of_near hn u y hDiag hs hη₀ hη'₀).trans
      (add_le_add le_rfl hError)
    refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨k,?_⟩⟩
    change t/(N*η') < ‖traceResolvent y E' η'-freeStieltjes u s E' η'‖
    apply (div_lt_iff₀ (mul_pos hN hη'₀)).2
    linarith only [hy',hNorm]
  refine (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ a, ∑ k, μ.real (bad a k) := Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin (M+1), ∑ _k : Fin (M+1), P :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => hPoint a k
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]; ring

end LevyProbe
