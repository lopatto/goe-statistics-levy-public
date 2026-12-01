module

public import Gaussian.SchurFluctuationAveragingNativeHighMoments
public import Gaussian.PolynomialSpectrumBound
public import Gaussian.LSYCenteredInterpolationCutoff
public import Gaussian.ShortRangeDuhamelPowerScales
public import Gaussian.GOEConditioning
public import Gaussian.GOEFlow

/-! With high probability the earlier Gaussian law is a regular start for the last increment. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace LevyProbe

/-- At one admissible variance time, the measured sharp trace estimate
supplies a closed high-probability set of regular intermediate matrices
down to the native microscopic height and through height ten. -/
theorem exists_eventually_lsy_deformedConditionalRegularity
    {δ A D : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) (hD : 0 ≤ D) :
    ∃ B > 1, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (G g s : ℝ), 0 < G → G ≤ 1 → (n:ℝ)^(δ-1) ≤ g →
      (n:ℝ)^(2*δ)*g < G → RegularAt u 0 G g 10 A → (n:ℝ)^δ*g ≤ s → s ≤ (n:ℝ)^(-δ)*G →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ good : Set (UpperEntries n), IsClosed good ∧ (gaussianFrom u s).real goodᶜ ≤ (n:ℝ)^(-D) ∧
        ∀ x ∈ good, RegularAt x 0 (G/2) ((n:ℝ)^(4*δ-1)) 10 B := by
  let H := 1/(16*A^2)
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1/2 := by unfold H; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [hA,sq_nonneg (A-1)]
  obtain ⟨C,hC,n₀,hLaw⟩ := deterministicGaussianLaw_with_characteristicInput
    δ (1/2) A hδ (by norm_num) (by norm_num) hA
  obtain ⟨W,hW,hTrace⟩ := eventually_gaussianFrom_traceResponse_arbitraryPowerTail
    hδ hδ₄ hA hδ (show 0 ≤ D+1 by positivity)
  let B := A+3+(20*C/H+1)+10/H*(C+1/(2*C))
  have hB : 1 < B := by
    have h : 0 ≤ (20*C/H+1)+10/H*(C+1/(2*C)) := by positivity
    dsimp only [B]
    linarith only [h,hA]
  have hBC : 20*C/H < B := by
    have h : 0 ≤ 10/H*(C+1/(2*C)) := by positivity
    dsimp only [B]
    linarith only [h,hA]
  have hBA : A+3 ≤ B := by
    exact (le_add_of_nonneg_right (show 0 ≤ 20*C/H+1 by positivity)).trans
      (le_add_of_nonneg_right (show 0 ≤ 10/H*(C+1/(2*C)) by positivity))
  have hBU : 10/H*(C+1/(2*C)) ≤ B :=
    le_add_of_nonneg_left (by positivity)
  have hFloor := ((tendsto_rpow_neg_atTop (show 0 < 1-4*δ by linarith only [hδ₄])).comp
    tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hH)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 n₀),hFloor,hTrace,
    eventually_gaussianFrom_opNorm_le_add_square_powerTail (D+1),
    eventually_shortRangeConstant_le_nat_rpow (2*C*W) (show 0 < 3*δ by positivity)]
    with n hn hFloor hTrace hNorm hSmall
  intro u G g s hG hG₁ hg hScale hReg hsLo hsHi hDiag
  let N := (n:ℝ)
  let L := N^(4*δ-1)
  let P := gaussianFrom u s
  let _ : IsProbabilityMeasure P := gaussianFrom_probability u s
  let J := Icc (-(G/2)) (G/2)
  let Iheight := Icc L H
  let op (x : UpperEntries n) :=
    ‖Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (symmetricFill x)‖
  let cap := {x : UpperEntries n | op x ≤ op u+N^2}
  let trace := ⋂ e : J, ⋂ y : Iheight,
    {x : UpperEntries n | ‖traceResolvent x e.val y.val-freeStieltjes u s e.val y.val‖ ≤ W*N^δ/(N*y.val)}
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn₀ : 0 < n := zero_lt_two.trans_le hn₂
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast hn₂
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hL₀ : 0 < L := Real.rpow_pos_of_pos hN _
  have hLH : L ≤ H := by
    have h : (n:ℝ)^(-(1-4*δ)) < H := hFloor
    rw [show -(1-4*δ)=4*δ-1 by ring] at h
    exact h.le
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le hsLo
  have hs₁ : s ≤ 1 := hsHi.trans ((mul_le_of_le_one_left hG.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))).trans hG₁)
  have hCap : IsClosed cap := isClosed_le (continuous_symmetricFill_opNorm n) continuous_const
  have hTraceClosed : IsClosed trace := by
    unfold trace
    refine isClosed_iInter fun e => isClosed_iInter fun y => ?_
    have hy : 0 < y.val := hL₀.trans_le y.property.1
    exact isClosed_le ((continuous_traceResolvent e.val y.val hy.ne').sub continuous_const).norm continuous_const
  have hReg₁ := regularAt_height_one_of_ten hReg
  have hBadT : P.real traceᶜ ≤ N^(-(D+1)) := by
    let bad := {x : UpperEntries n | ∃ e ∈ J, ∃ η ∈ Iheight,
      W*N^δ/(N*η) < ‖traceResolvent x e η-freeStieltjes u s e η‖}
    have hTail : P.real bad ≤ N^(-(D+1)) := by
      simpa only [bad,J,Iheight,L,N,zero_sub,zero_add] using
        hTrace u 0 G g s hG hG₁ hg hScale hReg₁ hsLo hsHi hDiag
    refine (measureReal_mono (s₂:=bad) ?_).trans hTail
    intro x hx
    change x ∉ trace at hx
    simp only [trace,mem_iInter,mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨e,y,hxy⟩ := hx
    exact ⟨e.val,e.property,y.val,y.property,hxy⟩
  have hBadN : P.real capᶜ ≤ N^(-(D+1)) := by
    simpa only [cap,Set.compl_ofPred,not_le] using hNorm u hs.le hs₁
  have hBad : P.real (cap ∩ trace)ᶜ ≤ N^(-D) := calc
    _ ≤ P.real capᶜ+P.real traceᶜ := by rw [compl_inter]; exact measureReal_union_le _ _
    _ ≤ N^(-(D+1))+N^(-(D+1)) := add_le_add hBadN hBadT
    _ ≤ N*N^(-(D+1)) := by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hN.le _)
    _ = _ := by nth_rw 1 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; congr 1; ring
  refine ⟨cap ∩ trace,hCap.inter hTraceClosed,hBad,?_⟩
  intro x hx
  have hxCap : op x ≤ op u+N^2 := hx.1
  have hxTrace (e : J) (y : Iheight) :
      ‖traceResolvent x e.val y.val-freeStieltjes u s e.val y.val‖ ≤ W*N^δ/(N*y.val) := by
    have ht : ∀ e : J, ∀ y : Iheight,
        ‖traceResolvent x e.val y.val-freeStieltjes u s e.val y.val‖ ≤ W*N^δ/(N*y.val) := by
      simpa only [trace,mem_iInter,mem_ofPred_eq] using hx.2
    exact ht e y
  have hxBound : op x ≤ N^(A+3) := calc
    _ ≤ N^A+N^2 := hxCap.trans (add_le_add hReg.2.1 le_rfl)
    _ ≤ N^(A+2)+N^(A+2) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN₁ (by simp; linarith))
    _ ≤ N*N^(A+2) := by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hN.le _)
    _ = _ := by nth_rw 1 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; congr 1; ring
  have hNear (e : J) (y : Iheight) :
      1/(2*C) ≤ (traceResolvent x e.val y.val).im ∧
      (traceResolvent x e.val y.val).im ≤ C+1/(2*C) := by
    have hy : 0 < y.val := hL₀.trans_le y.property.1
    have hNativeHeight : y.val ≤ 1-(1/2)*G := by linarith only [y.property.2,hH₁,hG₁]
    have he : e.val ∈ Icc (0-(1-(1/2))*G) (0+(1-(1/2))*G) := by
      rw [show (0:ℝ)-(1-1/2)*G = -(G/2) by ring,show (0:ℝ)+(1-1/2)*G = G/2 by ring]
      exact e.property
    obtain ⟨_,_,hLow,hHigh⟩ := hLaw n ((le_max_right _ _).trans hn) hn₀ u 0 G g s
      hG hG₁ hg hScale hReg₁ hsLo hsHi e.val y.val ⟨he,hy,le_of_lt hy,hNativeHeight⟩
    have hClock : N*L = N^(4*δ) := by
      unfold L
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      ring
    have hDen : N^(4*δ) ≤ N*y.val := hClock ▸ mul_le_mul_of_nonneg_left y.property.1 hN.le
    have hSize : W*N^δ/(N*y.val) ≤ 1/(2*C) := by
      have hPow : N^(4*δ) = N^(3*δ)*N^δ := by rw [← Real.rpow_add hN]; congr 1; ring
      have hSmall' : (2*C*W)*N^δ ≤ N^(4*δ) := by
        rw [hPow]
        exact mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN.le _)
      exact (div_le_div_iff₀ (mul_pos hN hy) (by positivity)).mpr (by
        rw [one_mul]
        exact (le_of_eq (by ring)).trans (hSmall'.trans hDen))
    have hIm := (Complex.abs_im_le_norm (traceResolvent x e.val y.val-freeStieltjes u s e.val y.val)).trans
      ((hxTrace e y).trans hSize)
    rw [Complex.sub_im] at hIm
    obtain ⟨ha,hb⟩ := abs_le.mp hIm
    constructor
    · have hInv : 1/C = 2*(1/(2*C)) := by field_simp
      linarith only [ha,hLow,hInv]
    · linarith only [hb,hHigh]
  refine ⟨hB,hxBound.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hBA),?_⟩
  intro e y hy
  have he : e ∈ J := by simpa only [J,zero_sub,zero_add] using hy.1
  have hLower : 1/B < H/(20*C) := by
    apply (div_lt_div_iff₀ (zero_lt_one.trans hB) (by positivity)).mpr
    have h := mul_lt_mul_of_pos_right hBC hH
    have hEq : 20*C/H*H = 20*C := by field_simp
    rw [hEq] at h
    simpa only [one_mul,mul_comm B H] using h
  by_cases hY : y ≤ H
  · obtain ⟨hAlo,hAhi⟩ := hNear ⟨e,he⟩ ⟨y,hy.2.2.1,hY⟩
    have hlo : H/(20*C) ≤ 1/(2*C) := by
      calc
        _ = (H/10)*(1/(2*C)) := by ring
        _ ≤ 1*(1/(2*C)) := mul_le_mul_of_nonneg_right
          ((div_le_one (by norm_num)).mpr (by linarith only [hH₁])) (by positivity)
        _ = _ := one_mul _
    have hhi : C+1/(2*C) ≤ 10/H*(C+1/(2*C)) := by
      have hUnit : 1 ≤ 10/H := (le_div_iff₀ hH).mpr (by linarith only [hH₁])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hUnit (by positivity : 0 ≤ C+1/(2*C))
    exact ⟨hLower.trans_le (hlo.trans hAlo),hAhi.trans (hhi.trans hBU)⟩
  · obtain ⟨hAlo,hAhi⟩ := hNear ⟨e,he⟩ ⟨H,hLH,le_rfl⟩
    obtain ⟨hyLow,hyHigh⟩ := traceResolvent_im_height x e hH (le_of_not_ge hY)
    have hP : 0 ≤ (traceResolvent x e H).im := (by positivity : 0 ≤ 1/(2*C)).trans hAlo
    have hRatio : H/10 ≤ H/y := div_le_div_of_nonneg_left hH.le hy.2.1 hy.2.2.2
    have hLow : H/(20*C) ≤ (traceResolvent x e y).im := calc
      _ = (H/10)*(1/(2*C)) := by ring
      _ ≤ (H/y)*(traceResolvent x e H).im := mul_le_mul hRatio hAlo (by positivity) (div_nonneg hH.le hy.2.1.le)
      _ ≤ _ := hyLow
    have hHi : (traceResolvent x e y).im ≤ 10/H*(C+1/(2*C)) :=
      hyHigh.trans (mul_le_mul (div_le_div_of_nonneg_right hy.2.2.2 hH.le) hAhi hP (by positivity))
    exact ⟨hLower.trans_le hLow,hHi.trans hBU⟩

end LevyProbe
