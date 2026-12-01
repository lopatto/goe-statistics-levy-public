module

public import Gaussian.DysonPaddedDilation

/-! Native additive unfolding on the actual ghost-splice event. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- On the ghost-splice event, normalized centered padded displacements
recombine with the canonical centers to give the exact native additive
unfolding and the same raw native shift. -/
theorem abs_dysonPadded_unfolded_sub_shift_le {n : ℕ} {ρ a₀ a₁ z₀ z₁ γ₀ γ₁ shift : ℝ}
    {e₀ e₁ eCentre eRow : ℝ} (hρ : 0 ≤ ρ)
    (h₀ : |dysonPaddedEnergyScale n*a₀-z₀| ≤ e₀)
    (h₁ : |dysonPaddedEnergyScale n*a₁-z₁| ≤ e₁)
    (hCentre : |γ₁-γ₀| ≤ eCentre)
    (hRow : |((2*n+1:ℕ):ℝ)*ρ*((z₁-γ₁)-(z₀-γ₀))-shift| ≤ eRow) :
    |((n+1:ℕ):ℝ)*ρ*(a₁-a₀)-shift| ≤
      eRow+((2*n+1:ℕ):ℝ)*ρ*(e₀+e₁+eCentre) := by
  let M := ((2*n+1:ℕ):ℝ)
  let N := ((n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  have hScale : M*κ = N := mul_dysonPaddedEnergyScale n
  have hMρ : 0 ≤ M*ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have hErr : |κ*a₁-z₁-(κ*a₀-z₀)+(γ₁-γ₀)| ≤ e₀+e₁+eCentre := calc
    _ ≤ |κ*a₁-z₁-(κ*a₀-z₀)|+|γ₁-γ₀| := abs_add_le _ _
    _ ≤ (|κ*a₁-z₁|+|κ*a₀-z₀|)+|γ₁-γ₀| := add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by linarith only [h₀,h₁,hCentre]
  change |N*ρ*(a₁-a₀)-shift| ≤ eRow+M*ρ*(e₀+e₁+eCentre)
  rw [← hScale]
  have hExpansion : M*κ*ρ*(a₁-a₀)-shift =
      (M*ρ*((z₁-γ₁)-(z₀-γ₀))-shift)+M*ρ*(κ*a₁-z₁-(κ*a₀-z₀)+(γ₁-γ₀)) := by ring
  rw [hExpansion]
  exact (abs_add_le _ _).trans (add_le_add hRow (by
    rw [abs_mul,abs_of_nonneg hMρ]
    exact mul_le_mul_of_nonneg_left hErr hMρ))

/-- The actual native unfolded additive label has the microscopic rank
amplitude given by rigidity, the signed canonical grid and the same
canonical center. -/
theorem abs_dysonPadded_unfolded_le_of_rigidity {n : ℕ} {ρ x z γ center j : ℝ}
    {eSplice eRigid eCenter eGrid : ℝ} (hρ : 0 < ρ)
    (hSplice : |dysonPaddedEnergyScale n*x-z| ≤ eSplice)
    (hRigid : |z-γ| ≤ eRigid) (hCenter : |center| ≤ eCenter)
    (hGrid : |((2*n+1:ℕ):ℝ)*ρ*(γ-center)-j| ≤ eGrid) :
    |((n+1:ℕ):ℝ)*ρ*x| ≤ |j|+eGrid+((2*n+1:ℕ):ℝ)*ρ*(eSplice+eRigid+eCenter) := by
  let M := ((2*n+1:ℕ):ℝ)
  let N := ((n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  have hScale : M*κ = N := mul_dysonPaddedEnergyScale n
  have hMρ : 0 ≤ M*ρ := mul_nonneg (Nat.cast_nonneg _) hρ.le
  have hErr : |κ*x-z+(z-γ)+center| ≤ eSplice+eRigid+eCenter := calc
    _ ≤ |κ*x-z+(z-γ)|+|center| := abs_add_le _ _
    _ ≤ (|κ*x-z|+|z-γ|)+|center| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hSplice hRigid) hCenter
  change |N*ρ*x| ≤ |j|+eGrid+M*ρ*(eSplice+eRigid+eCenter)
  rw [← hScale]
  have hExpansion : M*κ*ρ*x = j+(M*ρ*(γ-center)-j)+M*ρ*(κ*x-z+(z-γ)+center) := by ring
  rw [hExpansion]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right hGrid _)) ?_)
  rw [abs_mul,abs_of_nonneg hMρ]
  exact mul_le_mul_of_nonneg_left hErr hMρ

end LevyProbe
