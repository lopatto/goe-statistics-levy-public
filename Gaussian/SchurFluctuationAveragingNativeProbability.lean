module

public import Gaussian.SchurFluctuationAveragingHighMomentTail
public import Gaussian.SchurFluctuationAveragingProbabilityMesh
public import Gaussian.WeakDiagonalGrid
import Gaussian.GOEConditioning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Local.BulkMinorPowerMean

/-! Arbitrarily high pointwise Schur moments give high-probability microscopic
trace control simultaneously across the native spectral rectangle. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The native weak-grid and row-test failures together decay faster than
every fixed power of the size. -/
theorem eventually_nativeSchurGood_compl_budget (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ((((n^5 : ℕ) : ℝ)+1)^2*(n : ℝ)+(n : ℝ)^2+(n : ℝ)+1) *
        4*Real.exp (-(Real.log n)^2) ≤ (n : ℝ)^(-q) := by
  have hExp := eventually_exp_neg_logSq_div_le_nat_rpow one_pos (q+12)
  filter_upwards [hExp,eventually_ge_atTop (32 : ℕ)] with n hExp hn
  let N := (n : ℝ)
  have hN : 32 ≤ N := by
    change (32 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hN₁ : 1 ≤ N := by linarith
  have hPow : 1 ≤ N^5 := one_le_pow₀ hN₁
  have hN2 : N^2 ≤ N^11 := pow_le_pow_right₀ hN₁ (by decide)
  have hN11 : N ≤ N^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hN₁ (show (1 : ℕ) ≤ 11 by decide)
  have hS : (N^5+1)^2 ≤ (2*N^5)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hPow]) 2
  simp only [Nat.cast_pow]
  change ((N^5+1)^2*N+N^2+N+1)*4*Real.exp (-(Real.log N)^2) ≤ _
  calc
    _ ≤ ((2*N^5)^2*N+N^11+N^11+N^11)*4*Real.exp (-(Real.log N)^2) := by
      gcongr
      exact hN₁.trans hN11
    _ = 28*N^11*Real.exp (-(Real.log N)^2) := by ring
    _ ≤ 28*N^11*N^(-(q+12)) :=
      mul_le_mul_of_nonneg_left (by simpa only [div_one] using hExp) (by positivity)
    _ = (28/N)*N^(-q) := by
      rw [show 28*N^11*N^(-(q+12)) = 28*(N^11*N^(-(q+12))) by ring,
        ← Real.rpow_natCast N 11,← Real.rpow_add hN₀,
        show ((11 : ℕ) : ℝ)+(-(q+12)) = -q-1 by push_cast; ring,
        Real.rpow_sub hN₀,Real.rpow_one]
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((div_le_one hN₀).2 (by linarith only [hN])) (Real.rpow_nonneg hN₀.le _)

private theorem tendsto_log_power_div_size_power (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Real.log n)^k/(n : ℝ)^ε) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simpa only [Function.comp_def,Real.rpow_natCast] using h

/-- A fixed-order Schur moment bound on the native grid. This packages the
moment input to let the probability proof select the required order. -/
def NativeGaussianSchurMoments (δ A : ℝ) (p : ℕ) (K : ℝ) : Prop :=
  let H := 1/(16*A^2)
  ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
    0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
    Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
    Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
    (∀ i j, i ≠ j → symmetricFill u i j = 0) →
    let M := n^5
    let floor := (n : ℝ)^(4*δ-1)
    let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
    let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
    let d := fun i => symmetricFill u i i
    ∀ a k : Fin (M+1),
      let w := subordinatePoint u s (E a) (η k)
      (∫ y, ‖∑ i, ((inversePole d w i)^2 / (n : ℂ)) *
          gaussianSchurFluctuation y s i ∅ (E a) (η k)‖^(2*p) ∂(gaussianFrom u s)) ≤
        ((K*Real.log n)/((n : ℝ)*η k))^(2*p)

/-- A moment bound for a fixed input on the actual Gaussian spectral grid. -/
def GaussianTraceGridSchurBound {n : ℕ} (δ A : ℝ) (p : ℕ) (K : ℝ)
    (u : UpperEntries n) (E₀ r s : ℝ) : Prop :=
  let H := 1/(16*A^2)
  let M := n^5
  let floor := (n : ℝ)^(4*δ-1)
  let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
  let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
  let d := fun i => symmetricFill u i i
  ∀ a k : Fin (M+1),
    let w := subordinatePoint u s (E a) (η k)
    (∫ y, ‖∑ i, ((inversePole d w i)^2 / (n : ℂ)) *
        gaussianSchurFluctuation y s i ∅ (E a) (η k)‖^(2*p) ∂(gaussianFrom u s)) ≤
      ((K*Real.log n)/((n : ℝ)*η k))^(2*p)

/-- The actual continuum spectral trace event uses only a stable rectangle,
with the high moment condition supplied on its finite grid. -/
theorem eventually_gaussianFrom_traceResponse_arbitraryPowerTail_of_gridMoments
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (hε : 0 < ε) (hq : 0 ≤ q)
    (admissible : ∀ n : ℕ, UpperEntries n → ℝ → ℝ → ℝ → Prop)
    (hStable : ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r s : ℝ),
      admissible n u E₀ r s → StableGaussianTraceWindow δ A u E₀ r s)
    (hMom : ∀ p : ℕ, 0 < p → ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r s : ℝ), admissible n u E₀ r s →
        GaussianTraceGridSchurBound δ A p K u E₀ r s) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r s : ℝ),
      admissible n u E₀ r s →
      (gaussianFrom u s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
        ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ≤
        (n : ℝ)^(-q) := by
  intro H
  obtain ⟨p,hp⟩ := exists_nat_gt ((q+12)/ε)
  have hpε : q+12 ≤ (p : ℝ)*ε := ((div_lt_iff₀ hε).1 hp).le
  have hp₀ : 0 < p := by
    by_contra h
    have he : p = 0 := Nat.eq_zero_of_not_pos h
    rw [he,Nat.cast_zero,zero_mul] at hpε
    linarith only [hq,hpε]
  obtain ⟨K,hK,hMom⟩ := hMom p hp₀
  let c := 1/A
  let b := min 1 (c/(A*(1+(4*A^2)^2)))
  let R := min (c/4) (b*c/4)
  let C := 4*(1+1/c)+200000*Real.sqrt (A+R+2)/c+2/c
  let D := 8*A/b
  let W₀ := (1+(4*Real.sqrt (2*A/c)+2*A/c)+2*A*((D/c+1)*C)^2)/b
  have hA₀ := zero_lt_one.trans hA
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hR : 0 < R := by unfold R; exact lt_min (by positivity) (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hW₀ : 0 < W₀ := by unfold W₀; positivity
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_one (by positivity)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hLog₁ : Tendsto (fun n : ℕ => K*Real.log n/(n : ℝ)^(ε/2)) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    have h := hConst.mul (tendsto_log_power_div_size_power 1 (half_pos hε))
    simpa only [mul_zero,pow_one,mul_div_assoc] using h
  have hLog₄ := tendsto_log_power_div_size_power 4 hε
  refine ⟨W₀+6,by positivity,?_⟩
  filter_upwards [hMom,hStable,eventually_gaussianFrom_weakDiagonal_on_stableGrid hδ hδ₄ hA,
    eventually_weakDiagonal_mesh_budgets hδ hδ₄ hH hR hA₀ hb hC,
    eventually_nativeSchurGood_compl_budget (q+12),hLog₁.eventually (Iio_mem_nhds zero_lt_one),
    hLog₄.eventually (Iio_mem_nhds zero_lt_one),
    eventually_ge_atTop (3 : ℕ)] with n hMom hStable hWeak hBudget hExp hL₁ hL₄ hn₃
  intro u E₀ r s hAdmission
  have hStart := hStable u E₀ r s hAdmission
  have hr := hStart.radius_pos
  have hr₁ := hStart.radius_le_one
  have hs := hStart.time_pos
  have hDiag := hStart.diagonal
  have hStab := hStart.stable
  let N := (n : ℝ)
  let L := Real.log n
  let M := n^5
  let floor := N^(4*δ-1)
  let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
  let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
  let ξ := fun k => C*L^2/Real.sqrt (N*η k)
  let P := ((M : ℝ)+1)^2*N*4*Real.exp (-L^2)
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hn : 0 < n := by omega
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₃ : 3 ≤ N := by
    change (3 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn₃
  have hN₁ : 1 ≤ N := by linarith
  obtain ⟨hFloor,hFloorH,hL,_,_,_,hRates⟩ := hBudget
  have hM : 0 < M := pow_pos hn _
  have hNE := Real.rpow_pos_of_pos hN ε
  have hNE₁ := Real.one_le_rpow hN₁ hε.le
  have hLo₁ : K*L ≤ N^(ε/2) :=
    ((div_lt_iff₀ (Real.rpow_pos_of_pos hN _)).1 hL₁).le.trans_eq (one_mul _)
  have hLo₄ : L^4 ≤ N^ε := ((div_lt_iff₀ hNE).1 hL₄).le.trans_eq (one_mul _)
  have hLo : L ≤ N^ε := (show L ≤ L^4 by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show (1 : ℕ) ≤ 4 by decide)).trans hLo₄
  have hQ : P+(N+1)*4*Real.exp (-L^2) ≤ N^(-(q+12)) := by
    refine le_trans ?_ hExp
    change P+(N+1)*4*Real.exp (-L^2) ≤
      (((M : ℝ)+1)^2*N+N^2+N+1)*4*Real.exp (-L^2)
    unfold P
    calc
      _ = (((M : ℝ)+1)^2*N+N+1)*4*Real.exp (-L^2) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith only [sq_nonneg N]) (by norm_num)) (Real.exp_pos _).le
  have hPoint (a k : Fin (M+1)) :
      μ.real {y | (W₀*N^ε)/(N*η k) < ‖traceResolvent y (E a) (η k)-
        freeStieltjes u s (E a) (η k)‖} ≤ 2*N^(-(q+12)) := by
    let m₀ := freeStieltjes u s (E a) (η k)
    let ρ := (N*η k)⁻¹
    let t := N^ε*ρ
    have hv := bulkMeshHeight_mem_Icc hFloorH hM (Nat.le_of_lt_succ k.isLt)
    have hv₀ : 0 < η k := hFloor.trans_le hv.1
    have hNv := mul_pos hN hv₀
    have hρ : 0 ≤ ρ := inv_nonneg.mpr hNv.le
    have ht : 0 < t := by unfold t ρ; positivity
    have he : E a ∈ Icc (E₀-r/2) (E₀+r/2) :=
      intervalGridPoint_mem_Icc (by linarith only [hr]) hM a
    obtain ⟨hLow,hUp,_,hSlope⟩ := hStab (E a) (η k) he hv
    obtain ⟨hNη,hξ,hNear⟩ := hRates (η k) hv.1
    have hRc : R ≤ c/4 := min_le_left _ _
    have hNearR : D*ξ k ≤ R := hNear.trans (by linarith only [hR])
    have hSmall : (D/c+1)*ξ k ≤ 1/2 := by
      rw [show (D/c+1)*ξ k = (D*ξ k)/c+ξ k by ring]
      have h := (div_le_iff₀ hc).2 (hNear.trans (show R/2 ≤ (1/8)*c by linarith only [hRc]))
      linarith only [h,hξ]
    have hTrace : μ.real {y | D*ξ k < ‖traceResolvent y (E a) (η k)-m₀‖} ≤ P := by
      refine (measureReal_mono ?_).trans (hWeak u E₀ r s hStart)
      intro y hy
      exact ⟨a,k,Or.inl hy⟩
    have h := measureReal_gaussianFrom_traceResponse_gt_le_of_schurMoment hn u hDiag
      hs hv₀ hNη hc hb hD hL ht (Nat.mul_pos (by decide : 0 < 2) hp₀)
      hLow hUp hSlope hNearR hSmall hTrace
      (hMom u E₀ r s hAdmission a k)
    let T := (t+(4*L*Real.sqrt (2*A/c)+2*A/c)*ρ+2*A*((D/c+1)*ξ k)^2)/b
    change μ.real {y | T < ‖traceResolvent y (E a) (η k)-m₀‖} ≤
      P+(N+1)*4*Real.exp (-L^2)+((K*L/(N*η k))/t)^(2*p) at h
    have hR₂ : 2*A*((D/c+1)*ξ k)^2 = (2*A*((D/c+1)*C)^2)*L^4*ρ := by
      unfold ξ ρ
      rw [← mul_div_assoc,div_pow,Real.sq_sqrt hNv.le]
      ring
    have hT : T ≤ W₀*N^ε/(N*η k) := by
      unfold T W₀ t
      rw [hR₂]
      refine (div_le_div_of_nonneg_right
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (show 4*L*Real.sqrt (2*A/c)+2*A/c ≤
              (4*Real.sqrt (2*A/c)+2*A/c)*N^ε by
            rw [add_mul,show 4*L*Real.sqrt (2*A/c) = (4*Real.sqrt (2*A/c))*L by ring]
            exact add_le_add (mul_le_mul_of_nonneg_left hLo (by positivity))
              (le_mul_of_one_le_right (by positivity) hNE₁)) hρ))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLo₄ (by positivity)) hρ)) hb.le).trans_eq ?_
      unfold ρ
      ring
    have hRatio : ((K*L/(N*η k))/t) ≤ N^(-(ε/2)) := by
      calc
        _ = K*L/N^ε := by unfold t ρ; field_simp [hNv.ne',hNE.ne']
        _ ≤ N^(ε/2)/N^ε := div_le_div_of_nonneg_right hLo₁ hNE.le
        _ = _ := by rw [← Real.rpow_sub hN]; congr 1; ring
    have hPow : ((K*L/(N*η k))/t)^(2*p) ≤ N^(-(q+12)) := by
      refine (pow_le_pow_left₀ (by positivity) hRatio _).trans ?_
      rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
      apply Real.rpow_le_rpow_of_exponent_le hN₁
      push_cast
      nlinarith only [hpε]
    exact ((measureReal_mono (fun _ hy => hT.trans_lt hy)).trans h).trans
      ((add_le_add hQ hPow).trans_eq (by ring))
  have hFloor' : N⁻¹ ≤ floor := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])
  have hUniform := measureReal_traceResponse_uniform_le_of_mesh hn u hDiag μ
    hs.le hr₁ hFloor' hFloorH hH₁ (t := W₀*N^ε) (P := 2*N^(-(q+12))) hPoint
  refine ((measureReal_mono ?_).trans hUniform).trans ?_
  · rintro y ⟨e,he,v,hv,hy⟩
    refine ⟨e,he,v,hv,?_⟩
    refine (div_le_div_of_nonneg_right ?_ (mul_nonneg hN.le (hFloor.trans_le hv.1).le)).trans_lt hy
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by norm_num) hNE₁)
  · simp only [Nat.cast_pow]
    change (N^5+1)^2*(2*N^(-(q+12))) ≤ _
    have hGrid : (N^5+1)^2 ≤ (2*N^5)^2 := pow_le_pow_left₀ (by positivity)
      (by have h := one_le_pow₀ (n := 5) hN₁; linarith only [h]) 2
    calc
      _ ≤ (2*N^5)^2*(2*N^(-(q+12))) := mul_le_mul_of_nonneg_right hGrid (by positivity)
      _ = (8/N^2)*N^(-q) := by
        rw [show (2*N^5)^2*(2*N^(-(q+12))) = 8*(N^10*N^(-(q+12))) by ring,
          ← Real.rpow_natCast N 10,← Real.rpow_add hN,
          show ((10 : ℕ) : ℝ)+(-(q+12)) = -q-2 by push_cast; ring,
          Real.rpow_sub hN,Real.rpow_two]
        ring
      _ ≤ _ := by
        have hEight : 8 ≤ N^2 := by nlinarith only [hN₃,sq_nonneg (N-3)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((div_le_one (sq_pos_of_pos hN)).2 hEight) (Real.rpow_nonneg hN.le _)


/-- For `universalityperturbation2`, arbitrary-order Schur moments imply
one simultaneous microscopic trace bound with any prescribed polynomial
failure probability. -/
theorem eventually_gaussianFrom_traceResponse_arbitraryPowerTail_of_nativeMoments
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (hε : 0 < ε) (hq : 0 ≤ q)
    (hMom : ∀ p : ℕ, 0 < p → ∃ K > 0, NativeGaussianSchurMoments δ A p K) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
        ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ≤
        (n : ℝ)^(-q) := by
  intro H
  let admitted := fun (n : ℕ) (u : UpperEntries n) (E₀ r s : ℝ) =>
    ∃ η₀, 0 < r ∧ r ≤ 1 ∧ Real.rpow n (δ-1) ≤ η₀ ∧
      Real.rpow n (2*δ)*η₀ < r ∧ RegularAt u E₀ r η₀ 1 A ∧
      Real.rpow n δ*η₀ ≤ s ∧ s ≤ Real.rpow n (-δ)*r ∧
      (∀ i j, i ≠ j → symmetricFill u i j = 0)
  have hAdmission : ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r s : ℝ),
      admitted n u E₀ r s → StableGaussianTraceWindow δ A u E₀ r s := by
    filter_upwards [eventually_stableGaussianTraceWindow_of_regularAt hδ hA] with n hStart
    rintro u E₀ r s ⟨η₀,hr,hr₁,hη₀,hScale,hRegular,hs₀,hs₁,hDiag⟩
    exact hStart u E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hs₀ hs₁ hDiag
  have hMom' (p : ℕ) (hp : 0 < p) : ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r s : ℝ), admitted n u E₀ r s →
        GaussianTraceGridSchurBound δ A p K u E₀ r s := by
    obtain ⟨K,hK,hMom⟩ := hMom p hp
    dsimp [NativeGaussianSchurMoments] at hMom
    refine ⟨K,hK,?_⟩
    filter_upwards [hMom] with n hPoint
    rintro u E₀ r s ⟨η₀,hr,hr₁,hη₀,hScale,hRegular,hs₀,hs₁,hDiag⟩
    exact hPoint u E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hs₀ hs₁ hDiag
  obtain ⟨W,hW,hEstimate⟩ := eventually_gaussianFrom_traceResponse_arbitraryPowerTail_of_gridMoments
    hδ hδ₄ hA hε hq admitted hAdmission hMom'
  refine ⟨W,hW,?_⟩
  filter_upwards [hEstimate] with n hPoint
  intro u E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hs₀ hs₁ hDiag
  exact hPoint u E₀ r s ⟨η₀,hr,hr₁,hη₀,hScale,hRegular,hs₀,hs₁,hDiag⟩

end LevyProbe
