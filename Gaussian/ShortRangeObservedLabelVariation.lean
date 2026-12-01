module

public import Gaussian.ShortRangeActualExteriorVariation
public import Gaussian.ShortRangeLabelBochnerFTC
public import Gaussian.ShortRangeNativeDerivativeEnvelope
public import Gaussian.DysonWindowCenteredMasked

/-! The original shortened label variation with its source polynomial bounds. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal unitInterval Interval

namespace LevyProbe

/-- A measured family of shortened paths has its exact label equation and
Bochner endpoint identity on the same observation measure. -/
def ShortRangeObservedLabelVariation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    (x y : Ω → Fin n → ℝ) (C : Ω → DysonWindowPath n T) (Z X : Ω × I → DysonWindowPath n T)
    (m : Ω × I → C(Icc (0:ℝ) T,ℝ)) (gap : ℝ) (centerSlope L : ℝ≥0) (error : ℝ) : Prop :=
  let N := (n:ℝ)
  let bound (w : Ω) := (2*N⁻¹*N*(gap*gap)⁻¹)*‖x w-y w‖+(centerSlope:ℝ)
  let lip (w : Ω) : ℝ≥0 := ⟨‖x w-y w‖+T*bound w, by
    have hN : 0 ≤ N := Nat.cast_nonneg _
    dsimp [bound]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hT (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hN)) hN)
        (inv_nonneg.mpr (mul_self_nonneg gap))) (norm_nonneg _)) centerSlope.coe_nonneg))⟩
  let F (p : Ω × I) := shortRangeExteriorForcePath J ext N (Z p) (m p)
  ∃ (Y : Ω × I → DysonWindowPath n T) (Dlabel : Ω × ℝ → DysonWindowPath n T)
    (ξ : Ω × I → ℝ → Fin n → ℝ) (safe : Ω → Set I),
    Measurable Y ∧ Measurable Dlabel ∧
    (∀ a : I, ∀ᵐ w ∂P, a ∈ safe w ∧ Y (w,a) = X (w,a)) ∧
    ∀ᵐ w ∂P,
      IsOpen (safe w) ∧ (∀ᵐ a : I, a ∈ safe w) ∧ (0:I) ∈ safe w ∧ (1:I) ∈ safe w ∧
      LipschitzWith (lip w) (fun a : I => Y (w,a)) ∧
      (∀ a ∈ safe w,
        AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
          (dysonInterpolateInitial a.val (x w) (y w))
          (C w+dysonWindowSignalPrimitive hT (F (w,a))) (Y (w,a)) ∧
        ∀ t, StrictMono (Y (w,a) t)) ∧
      (∀ a : I, Measurable (ξ (w,a)) ∧ ContinuousOn (ξ (w,a)) (Ioc 0 T) ∧
        IntervalIntegrable (ξ (w,a)) volume 0 T) ∧
      (∀ a : I, ∀ t i, i ∉ ext → ξ (w,a) t i = 0) ∧
      (∀ a : I, ∀ t ∈ Ioc 0 T, ‖ξ (w,a) t‖ ≤ bound w) ∧
      (∀ a ∈ safe w, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => Y (w,projIcc 0 1 zero_le_one b)) (Dlabel (w,a.val)) a.val ∧
        Dlabel (w,a.val) ⟨0,le_rfl,hT⟩ = x w-y w ∧
        ∀ s r : ℝ, 0 < s → r ≤ T →
          ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
            (extendDysonWindowPath hT (Y (w,a)) t) (extendDysonWindowPath hT (Y (w,a)) t))
            (ξ (w,a)) (extendDysonWindowPath hT (Dlabel (w,a.val))) (Icc s r)) ∧
      (∀ t i, IntervalIntegrable (fun a => Dlabel (w,a) t i) volume 0 1 ∧
        ∫ a in (0:ℝ)..1, Dlabel (w,a) t i = X (w,1) t i-X (w,0) t i) ∧
      (∀ᵐ a : I, ‖Dlabel (w,a.val)‖ ≤ L) ∧
      IntervalIntegrable (fun a : ℝ => Dlabel (w,a)) volume 0 1 ∧
      (∫ a in (0:ℝ)..1, Dlabel (w,a)) = X (w,1)-X (w,0) ∧
      ‖(∫ a in (0:ℝ)..1, Dlabel (w,a))-
        (dysonWindowCenteredByRate hT (Z (w,1)) (m (w,1))-
          dysonWindowCenteredByRate hT (Z (w,0)) (m (w,0)))‖ ≤ error

/-- The safe-label derivative on a common carrier is polynomially
bounded with the original reciprocal cap, and integrates to the two actual
shortened endpoints. Centering the full endpoints adds their omission errors. -/
theorem shortRangeObservedLabelVariation_of_actual_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {n : ℕ} {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (J : Fin (n+1) → Finset (Fin (n+1))) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin (n+1))) {Cgap : ℝ} (hCgap : 0 < Cgap) {k : ℕ} (hk : 1 ≤ k)
    (hSize : 16*Cgap^2+3 ≤ ((n+1:ℕ):ℝ)) (A : ℝ)
    {x y : Ω → Fin (n+1) → ℝ} (hx : Measurable x) (hy : Measurable y)
    {C : Ω → DysonWindowPath (n+1) T} (hC : Measurable C)
    {Z X : Ω × I → DysonWindowPath (n+1) T} (hZ : Measurable Z)
    {m : Ω × I → C(Icc (0:ℝ) T,ℝ)} (hm : Measurable m)
    {d : Ω × I → ℝ → ℝ} {err : ℝ} :
    let N := ((n+1:ℕ):ℝ)
    let minGap := (1/(N*Cgap))*(k:ℝ)/2
    let F (u : Ω × I) := shortRangeExteriorForcePath J ext N (Z u) (m u)
    (∀ᵐ w ∂P,
      ‖x w-y w‖ ≤ 2*N^A ∧
      Continuous (fun a : I => Z (w,a)) ∧
      (∀ a : I, ((dysonInterpolateInitial a.val (x w) (y w),C w),Z (w,a)) ∈
        dysonWindowSolutionGraph (n+1) hT.le) ∧
      (∀ a : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
        HasDerivWithinAt (fun b : ℝ => m (w,projIcc 0 1 zero_le_one b) t)
          (d (w,a) t.val) (Icc 0 1) a.val) ∧
      (∀ a : I, ContinuousOn (d (w,a)) (Ioc 0 T)) ∧
      (∀ a : I, ∀ t ∈ Ioc 0 T, |d (w,a) t| ≤ N^(A+2)) ∧
      ∀ (a : I) t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i →
        minGap ≤ |Z (w,a) t i-Z (w,a) t j|) →
    (∀ a : I, ∀ᵐ w ∂P, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial a.val (x w) (y w))
      (C w+dysonWindowSignalPrimitive hT.le (F (w,a))) (X (w,a)) ∧ ∀ t, StrictMono (X (w,a) t)) →
    (∀ a : I, ∀ᵐ w ∂P, ‖X (w,a)-dysonWindowCenteredByRate hT.le (Z (w,a)) (m (w,a))‖ ≤ err) →
    ShortRangeObservedLabelVariation P hT.le J ext x y C Z X m minGap
      ⟨N^(A+2),Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
      ⟨N^(A+4),Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ (2*err) := by
  intro N minGap F hGood hActual hClose
  have hSize' : 16*Cgap^2+3 ≤ N := hSize
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ n+1)
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hMin : 0 < minGap := by dsimp [minGap]; positivity
  let Mderiv : ℝ≥0 := ⟨N^(A+2),Real.rpow_nonneg hN.le _⟩
  have hVarGood : ∀ᵐ w ∂P, Continuous (fun a : I => Z (w,a)) ∧
      (∀ a : I, ((dysonInterpolateInitial a.val (x w) (y w),C w),Z (w,a)) ∈
        dysonWindowSolutionGraph (n+1) hT.le) ∧
      (∀ a : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
        HasDerivWithinAt (fun b : ℝ => m (w,projIcc 0 1 zero_le_one b) t)
          (d (w,a) t.val) (Icc 0 1) a.val) ∧
      (∀ a : I, ContinuousOn (d (w,a)) (Ioc 0 T)) ∧
      (∀ a : I, ∀ t ∈ Ioc 0 T, ‖d (w,a) t‖ ≤ Mderiv) ∧
      ∀ (a : I) t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i →
        minGap ≤ |Z (w,a) t i-Z (w,a) t j| := by
    filter_upwards [hGood] with w hw
    obtain ⟨_,hContinuous,hGraph,hDer,hC,hBound,hGap⟩ := hw
    refine ⟨hContinuous,hGraph,hDer,hC,?_,hGap⟩
    intro a t ht
    change ‖d (w,a) t‖ ≤ N^(A+2)
    simpa only [Real.norm_eq_abs] using hBound a t ht
  obtain ⟨Y,Dlabel,ξ,safe,hY,hDlabel,hAgree,hLabel⟩ :=
    ae_exists_shortRangeActualExteriorVariation (P:=P) (A:=X) (d:=d) (M:=Mderiv)
      hT J hJ ext hN hMin hx hy hC hZ hm hVarGood hActual
  refine ⟨Y,Dlabel,ξ,safe,hY,hDlabel,hAgree,?_⟩
  filter_upwards [hLabel,hGood,hAgree 0,hAgree 1,hClose 0,hClose 1] with w hLab hw h0 h1 hClose0 hClose1
  obtain ⟨hOpen,hAE,hSafe0,hSafe1,hLip,hSol,hξ,hSupport,hForce,hDer,hFTC⟩ := hLab
  let rough := ‖x w-y w‖
  let bound : ℝ := (2*N⁻¹*N*(minGap*minGap)⁻¹)*rough+Mderiv
  have hPow : 0 ≤ N^(A+3) := Real.rpow_nonneg hN.le _
  have hRough : rough ≤ 2*N^(A+1) :=
    hw.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) (by norm_num))
  have hForceBound : bound ≤ (16*Cgap^2+1)*N^(A+3) := by
    have hMder : (Mderiv:ℝ) ≤ 1*N^((A+1)+1) := by
      have he : A+2 = (A+1)+1 := by ring
      change N^(A+2) ≤ 1*N^((A+1)+1)
      rw [one_mul,← he]
    have h := shortRange_native_derivativeEnvelope_le (N:=N) (Cgap:=Cgap)
      (k:=(k:ℝ)) (A:=A+1) (rough:=rough) (M:=(Mderiv:ℝ)) (D₀:=2) (K:=1)
      hN₁ hCgap (by exact_mod_cast hk) (by norm_num) (by norm_num) hRough hMder
    have he : A+1+2 = A+3 := by ring
    simpa only [bound,he,show 8*Cgap^2*2+1 = 16*Cgap^2+1 by ring] using h
  have hScale : N*N^(A+3) = N^(A+4) := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hLbound : rough+T*bound ≤ N^(A+4) := by
    have hBound₀ : 0 ≤ bound := by dsimp [bound]; positivity
    have hRough' : rough ≤ 2*N^(A+3) := hRough.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) (by norm_num))
    calc
      _ ≤ 2*N^(A+3)+(16*Cgap^2+1)*N^(A+3) :=
        add_le_add hRough' ((mul_le_of_le_one_left hBound₀ hT₁).trans hForceBound)
      _ = (16*Cgap^2+3)*N^(A+3) := by ring
      _ ≤ N*N^(A+3) := mul_le_mul_of_nonneg_right hSize hPow
      _ = _ := hScale
  have hLip' : LipschitzWith ⟨N^(A+4),Real.rpow_nonneg hN.le _⟩ (fun a : I => Y (w,a)) := by
    apply hLip.weaken
    exact NNReal.coe_le_coe.mp hLbound
  have hComp (t : Icc (0:ℝ) T) (i : Fin (n+1)) :
      ∫ b in (0:ℝ)..1, Dlabel (w,b) t i = Y (w,1) t i-Y (w,0) t i := by
    rw [h1.2,h0.2]
    exact (hFTC t i).2
  have hDL : Measurable (fun a => Dlabel (w,a)) := hDlabel.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hDnorm,hDI,hDint⟩ := shortRangeLabelBochnerFTC_of_safe_labels hLip' hDL hAE
    (fun a ha ht => (hDer a ha ht).1) hComp
  have hXint : (∫ b in (0:ℝ)..1, Dlabel (w,b)) = X (w,1)-X (w,0) := by
    rw [hDint,h1.2,h0.2]
  have hIntegralError :
      ‖(∫ b in (0:ℝ)..1, Dlabel (w,b))-
        (dysonWindowCenteredByRate hT.le (Z (w,1)) (m (w,1))-
          dysonWindowCenteredByRate hT.le (Z (w,0)) (m (w,0)))‖ ≤ 2*err := by
    rw [hXint]
    have he : X (w,1)-X (w,0)-
        (dysonWindowCenteredByRate hT.le (Z (w,1)) (m (w,1))-
          dysonWindowCenteredByRate hT.le (Z (w,0)) (m (w,0))) =
        (X (w,1)-dysonWindowCenteredByRate hT.le (Z (w,1)) (m (w,1)))-
          (X (w,0)-dysonWindowCenteredByRate hT.le (Z (w,0)) (m (w,0))) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hClose1 hClose0).trans_eq (by ring))
  exact ⟨hOpen,hAE,hSafe0,hSafe1,hLip,hSol,hξ,hSupport,hForce,hDer,hFTC,hDnorm,hDI,hXint,hIntegralError⟩

end LevyProbe
