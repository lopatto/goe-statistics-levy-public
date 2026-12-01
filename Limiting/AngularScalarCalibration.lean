module

public import Limiting.AngularZeroSeed
public import Limiting.FixedPoint
public import Limiting.MomentTransformBounds

/-! Calibrate the angular branch's real endpoint to the scalar Stieltjes transform. -/

@[expose] public section
noncomputable section

open Set

namespace LevyProbe

/-- `s1zomegammualpha`: an entry-law independent neighborhood of the positive
angular seed has endpoint values in the scalar sector after normalization. -/
theorem exists_angularEndpoint_sector_radius {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ r > 0, ∀ x : ℂ, ‖x-(angularZeroSeedValue β:ℂ)‖ < r →
      sector β (x/(Real.Gamma (1-β):ℂ)) := by
  let Γ := Real.Gamma (1-β)
  let q := angularZeroSeedValue β
  let U : Set ℂ := {x | sectorInterior β (x/(Γ:ℂ))}
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hOpen : IsOpen U := (isOpen_sectorInterior hβ hβ₁).preimage
    (continuous_id.div_const (Γ:ℂ))
  have hCenter : (q:ℂ) ∈ U := by
    have hA : 0 < q/Γ := div_pos hq hΓ
    refine ⟨by rw [← Complex.ofReal_div,Complex.ofReal_re]; exact hA,?_⟩
    change |((q:ℂ)/(Γ:ℂ)).arg| < _
    rw [← Complex.ofReal_div,Complex.arg_ofReal_of_nonneg hA.le,abs_zero]
    positivity
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  refine ⟨r,hr,fun x hx => sectorInterior_sector hβ.le hβ₁.le ?_⟩
  apply hU
  simpa only [Metric.mem_ball,dist_eq_norm] using hx

/-- `s1zomegammualpha`: the fractional scalar endpoint fixed-point identity,
combined with sector uniqueness, identifies the first moment with the
limiting Stieltjes transform. -/
theorem stieltjes_eq_angularScalarMoment_of_endpoint {α : ℝ} (hα : α ∈ Ioo 0 2)
    {z x : ℂ} (hz : 0 < z.im)
    (hSector : sector (α/2) (x/(Real.Gamma (1-α/2):ℂ)))
    (hEndpoint : x = (Real.Gamma (1-α/2):ℂ)*scalarMomentTransform (α/2) (α/2) z x) :
    stieltjes α z = Complex.I*scalarMomentTransform (α/2) 1 z x := by
  let β := α/2
  let Γ := Real.Gamma (1-β)
  let y := x/(Γ:ℂ)
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hΓ : (Γ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).ne'
  have hMoment : scalarMomentTransform β β z x = phi α z y := by
    rw [scalarMomentTransform_eq_laplaceMoment hβ₁,phi_eq_laplaceMoment]
    change (Real.Gamma β:ℂ)⁻¹*laplaceMoment β (β-1) z y =
      laplaceMoment β (β-1) z y/(Real.Gamma β:ℂ)
    rw [div_eq_mul_inv,mul_comm]
  have hEq : x = (Γ:ℂ)*phi α z y := hEndpoint.trans (congrArg (fun v : ℂ => (Γ:ℂ)*v) hMoment)
  have hFix : phi α z y = y := by
    calc
      _ = ((Γ:ℂ)*phi α z y)/(Γ:ℂ) := by field_simp [hΓ]
      _ = y := congrArg (fun v : ℂ => v/(Γ:ℂ)) hEq.symm
  have hSpec := fixedPoint_spec hα.1 hα.2 hz
  have hY := phi_sector_fixedPoint_unique hα.1 hα.2 hz hSector hSpec.1 hFix hSpec.2
  unfold stieltjes
  rw [← hY,scalarMomentTransform_eq_laplaceMoment hβ₁,psi_eq_laplaceMoment]
  simp only [Real.Gamma_one,Complex.ofReal_one,inv_one,one_mul,sub_self]
  rfl

end LevyProbe
