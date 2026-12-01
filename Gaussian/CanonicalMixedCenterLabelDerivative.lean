module

public import Gaussian.AffinePhysicalCenterJointDerivative
public import Gaussian.AffineCenterRateSlopeBound
public import Gaussian.CanonicalMixedBulkWindow
public import Gaussian.SpectralMeasurePoissonMass

/-! Exact label differentiation on the same physical fixed-rank mixed reference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The canonical real bulk identifies the fixed-rank drift for every positive
time. The positive-time label derivative is joint-continuous and is bounded
uniformly as time decreases to zero by the two second-pole estimates. -/
theorem exists_canonicalMixed_center_label_derivative
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {base speed : ℝ → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {Vχ : ℝ} (hVχ : 0 ≤ Vχ) (hWeight : ∀ᵐ x ∂μ, |speed x| ≤ Vχ)
    (ν : ℝ → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    (hMap : ∀ a ∈ Icc (0:ℝ) 1, ν a = μ.map (affineSpectralPosition base speed a))
    {E R T t₀ c D b V P ρ₀ rank Qχ : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hb : 0 < b)
    (hBulk : ∀ a ∈ Icc (0:ℝ) 1, CanonicalMixedBulkWindow (ν a) E R T t₀ c D b V P ρ₀)
    (hRank : ∀ a ∈ Icc (0:ℝ) 1, (ν a).real (Iic E) = rank)
    (hWeighted : ∀ a ∈ Icc (0:ℝ) 1, ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ 2*R+Real.sqrt T →
      ‖∫ x, (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ‖ ≤ Qχ) :
    let J := Icc (0:ℝ) 1
    let S := Ioc (0:ℝ) T
    let γ := fun a t => classicalSpectralLocation
      (fun e => (freeSpectralMeasureLaw (ν a) t).real (Iic e)) rank
    let M := fun (a t e : ℝ) => freeSpectralMeasureStieltjes (ν a) t (e:ℂ)
    let d := fun a t => affineSpectralCenterRateSlope μ base speed a t (γ a t) (M a t (γ a t))
    Continuous (fun p : J × S => d p.1.val p.2.val) ∧
    (∀ a ∈ J, ∀ t ∈ S, HasDerivWithinAt (fun q : ℝ => (M q t (γ q t)).re) (d a t) J a) ∧
    ∀ a ∈ J, ∀ t ∈ S, |d a t| ≤ (Vχ*(P/t₀)+Qχ)/b := by
  intro J S γ M d
  have hE (a : ℝ) (ha : a ∈ J) (t : ℝ) (ht : t ∈ S) :
      γ a t ∈ Ioo (E-2*R) (E+2*R) := by
    have h := (hBulk a ha).classical.2 t (Ioc_subset_Icc_self ht)
    rw [hRank a ha] at h
    exact ⟨by linarith only [h.1.1,hR],by linarith only [h.1.2,hR]⟩
  have hIm (a : ℝ) (ha : a ∈ J) (t : ℝ) (ht : t ∈ S) (e : ℝ)
      (he : e ∈ Ioo (E-2*R) (E+2*R)) : c*Real.pi ≤ (M a t e).im :=
    (le_div_iff₀ Real.pi_pos).mp ((hBulk a ha).physical t ht e he).1
  have hFix (a : ℝ) (ha : a ∈ J) (t : ℝ) (ht : t ∈ S) (e : ℝ)
      (he : e ∈ Ioo (E-2*R) (E+2*R)) :
      M a t e = spectralMeasureStieltjes (ν a) ((e:ℂ)+(t:ℂ)*M a t e) :=
    ((hBulk a ha).physical t ht e he).2.2.1.symm
  have hFullRank (a : ℝ) (ha : a ∈ J) (t : ℝ) (ht : t ∈ S) :
      affineFreeCDFAt μ base speed t a (γ a t:ℂ) (M a t (γ a t)) = rank := by
    rw [affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map μ hBase hSpeed,← hMap a ha,
      ← ((hBulk a ha).physical t ht _ (hE a ha t ht)).2.2.2]
    have h := (hBulk a ha).classical.2 t (Ioc_subset_Icc_self ht)
    rw [hRank a ha] at h
    exact h.2.1
  obtain ⟨hC,hDer⟩ := affinePhysicalCenter_joint_label_derivative μ hBase hSpeed hWeight γ M
    (mul_pos hc Real.pi_pos) hE hIm (fun a ha t ht e he => by rw [← hMap a ha]; exact hFix a ha t ht e he)
    hFullRank
  refine ⟨hC,hDer,?_⟩
  intro a ha t ht
  let e := γ a t
  let m := M a t e
  let w := (e:ℂ)+(t:ℂ)*m
  let f := affineSpectralKernel base speed a w
  have he := hE a ha t ht
  have hm : 0 < m.im := (mul_pos hc Real.pi_pos).trans_le (hIm a ha t ht e he)
  have hw : 0 < w.im := by
    change 0 < ((e:ℂ)+(t:ℂ)*m).im
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht.1 hm
  have hMapK : ∫ x, (f x)^2 ∂μ = ∫ y, (spectralCauchyKernel w y)^2 ∂(ν a) := by
    rw [hMap a ha,integral_map (measurable_affineSpectralPosition hBase hSpeed a).aemeasurable
      ((continuous_spectralCauchyKernel hw).measurable.pow_const 2).aestronglyMeasurable]
    rfl
  have hEm : |e-E| ≤ 2*R := abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩
  have hMove := norm_subordination_shift_le_sqrt (ν a) ht.1
    (by rw [Complex.ofReal_im]) hm (hFix a ha t ht e he).symm
  have hCorridor : |w.re-E| ≤ 2*R+Real.sqrt T := by
    change |((e:ℂ)+(t:ℂ)*m).re-E| ≤ _
    rw [Complex.add_re,Complex.ofReal_re,show e+((t:ℂ)*m).re-E = (e-E)+((t:ℂ)*m).re by ring]
    exact (abs_add_le ..).trans (add_le_add hEm
      ((Complex.abs_re_le_norm _).trans <| hMove.trans (Real.sqrt_le_sqrt ht.2)))
  have hStable := (hBulk a ha).stable t ht e he
  exact abs_affineSpectralCenterRateSlope_le_of_weighted_poles μ hBase hSpeed hm hVχ hWeight hb hw
    (by rw [← spectralMeasureStieltjes_map_affine μ hBase hSpeed a hw,← hMap a ha]; exact (hFix a ha t ht e he).symm)
    (hMapK ▸ hStable.1) (hWeighted a ha w hw hCorridor) (hMapK ▸ hStable.2)

end LevyProbe
