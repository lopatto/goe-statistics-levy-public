module

public import Gaussian.LSYPaddedObservedCenterClock
public import Gaussian.InterpolationEndpointDrift

/-! The original endpoint center comparison in the selected physical clock. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The two selected padded centers are compared in the original native
clock using the same endpoint traces at one positive microscopic height. -/
theorem abs_lsyPaddedObservedCenterPhysical_sub_le {n : ℕ} {κ T t₀ radius energyCap Bpole Btrace e : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (_ht₀ : 0 < t₀) (hR : 0 < radius) (_hPole : 0 ≤ Bpole)
    (μ : Bool → Measure ℝ) (Γ rate : Bool → C(Icc (0:ℝ) (κ*T),ℝ)) (Z : Bool → DysonWindowPath n (κ*T))
    (q : ℝ) (hC : ∀ b, LSYPaddedObservedCenter (μ b) (mul_nonneg hκ.le hT) q (Γ b) (rate b))
    (hLocal : ∀ b, LSYPaddedObservedCenterLocalLaw (μ b) (Γ b) (rate b) (Z b)
      radius energyCap (κ*t₀) Bpole Btrace e)
    {B K η : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hη : 0 < η) (hSmall : K*T ≤ 1/2)
    (hMod : 2*(Bpole/t₀) ≤ K) {g : ℝ → ℝ} (hg₀ : g 0 = 0) (hg : ContinuousOn g (Icc (0:ℝ) T))
    (m mη : ℝ → ℝ → ℂ) (x₀ x₁ : ℝ → ℂ)
    (hgD : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt g (-(m s (g s)).re) s) :
    let f (b : Bool) := lsyPaddedCenterPhysical κ T (mul_nonneg hκ.le hT) (Γ b)
    let _h : 0 ≤ κ*T := mul_nonneg hκ.le hT
    let z (E : ℝ) := (E:ℂ)+(η:ℂ)*Complex.I
    let mPad (b : Bool) (s : ℝ) (z : ℂ) := freeSpectralMeasureStieltjes (μ b) (κ*s) ((κ:ℂ)*z)
    (∀ s ∈ Ioo (0:ℝ) T,
      ‖mη s (f true s)-m s (f true s)‖ ≤ K*η ∧ ‖m s (f true s)-m s (g s)‖ ≤ K*|f true s-g s|) →
    (∀ s ∈ Ioo (0:ℝ) T,
      ‖mPad false s (z 0)-x₀ s‖ ≤ B/η ∧ |(x₀ s).re| ≤ B/η ∧
      |(x₁ s).re-(mPad true s (z (f true s))).re| ≤ B/η ∧
      |(x₁ s).re-(mη s (f true s)).re| ≤ B/η) →
    ∀ s ∈ Icc (0:ℝ) T, |f false s| ≤ 4*T*(B/η+K*η) ∧ |f true s-g s| ≤ 4*T*(B/η+K*η) := by
  intro f h z mPad hNative hTrace
  have hf (b : Bool) : ContinuousOn (f b) (Icc (0:ℝ) T) :=
    (continuous_lsyPaddedCenterPhysical κ T h (Γ b)).continuousOn
  have hf₀ (b : Bool) : f b 0 = 0 := by
    change Γ b (projIcc 0 (κ*T) h (κ*0))/κ = 0
    rw [mul_zero,projIcc_of_mem h (left_mem_Icc.2 h),(hC b).zero,zero_div]
  have hDer (b : Bool) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (f b) (-(mPad b s (f b s:ℂ)).re) s :=
    hasDerivAt_lsyPaddedCenterPhysical hκ (hC b) (hLocal b) hs
  have hLoc (b : Bool) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : κ*f b s ∈ Ioo (-radius) radius := by
    have hs' : κ*s ∈ Icc (0:ℝ) (κ*T) := ⟨mul_nonneg hκ.le hs.1,mul_le_mul_of_nonneg_left hs.2 hκ.le⟩
    have he : κ*f b s = Γ b ⟨κ*s,hs'⟩ := by
      dsimp only [f,lsyPaddedCenterPhysical]
      rw [projIcc_of_mem h hs']
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hκ.ne'
    rw [he]
    exact (hLocal b).position ⟨κ*s,hs'⟩
  have hZe (E : ℝ) : (z E).re = E := by simp [z,Complex.mul_re]
  have hZi (E : ℝ) : (z E).im = η := by simp [z,Complex.mul_im]
  have hZ₀ : z 0 = (η:ℂ)*Complex.I := by simp [z]
  have hStrip (x : ℝ) (hx : x ∈ Ioo (-radius) radius) : x ∈ Ioo (-(2*radius)) (2*radius) :=
    ⟨by linarith only [hx.1,hR],by linarith only [hx.2,hR]⟩
  have hShift (E : ℝ) : ‖(E:ℂ)-z E‖ = η := by
    dsimp only [z]
    rw [sub_add_cancel_left,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hη.le]
  have hMix (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      ‖mPad false s (f false s:ℂ)-mPad false s ((η:ℂ)*Complex.I)‖ ≤ K*(η+|f false s|) ∧
      ‖mPad true s (f true s:ℂ)-mPad true s (z (f true s))‖ ≤ K*η := by
    have hLoc₀ := hStrip _ (hLoc false s (Ioo_subset_Icc_self hs))
    have hLoc₁ := hStrip _ (hLoc true s (Ioo_subset_Icc_self hs))
    have hLocZ : (0:ℝ) ∈ Ioo (-(2*radius)) (2*radius) := ⟨by linarith only [hR],by positivity⟩
    have hA := norm_lsyPaddedCenterPhysical_trace_sub_le hκ (hLocal false) (Ioo_subset_Ioc_self hs)
      (z₀ := z 0) (z₁ := (f false s:ℂ))
      (by rw [Complex.re_ofReal_mul,hZe,mul_zero]; exact hLocZ)
      (by rw [Complex.re_ofReal_mul,Complex.ofReal_re]; exact hLoc₀)
      (by rw [hZi]; exact hη.le) (by simp)
    have hB₁ := norm_lsyPaddedCenterPhysical_trace_sub_le hκ (hLocal true) (Ioo_subset_Ioc_self hs)
      (z₀ := z (f true s)) (z₁ := (f true s:ℂ))
      (by rw [Complex.re_ofReal_mul,hZe]; exact hLoc₁)
      (by rw [Complex.re_ofReal_mul,Complex.ofReal_re]; exact hLoc₁)
      (by rw [hZi]; exact hη.le) (by simp)
    refine ⟨?_,?_⟩
    · rw [hZ₀] at hA
      refine hA.trans ((mul_le_mul_of_nonneg_right hMod (norm_nonneg _)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hK
      exact (norm_sub_le _ _).trans_eq (by
        rw [norm_mul,Complex.norm_I,mul_one]
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hη.le]
        exact add_comm _ _)
    · rw [hShift] at hB₁
      exact hB₁.trans (mul_le_mul_of_nonneg_right hMod hη.le)
  refine abs_interpolationEndpointDrift_le hT hK hB hη hSmall (hf false) (hf true) hg
    (hf₀ false) ((hf₀ true).trans hg₀.symm) (mPad false) (mPad true) m mη x₀ x₁
    (fun s hs => ⟨hDer false s hs,hDer true s hs,hgD s hs⟩) hMix hNative ?_
  intro s hs
  rw [← hZ₀]
  simpa only [z,Complex.ofReal_zero,zero_add] using hTrace s hs

end LevyProbe
