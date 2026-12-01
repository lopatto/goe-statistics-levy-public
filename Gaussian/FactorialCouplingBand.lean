module

public import Gaussian.FactorialCoupling
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Embedding.Basic

/-! Localizing coupled ordered spectra and transporting their label convention. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- Ordered distinct sums are unchanged by a simultaneous relabeling of the
eigenvalues, using the corresponding permutation of embeddings. -/
theorem sum_orderedFactorialSum_relabel {n k : ℕ} {α E : Type*} [AddCommMonoid E]
    (σ : Fin n ≃ Fin n) (x : Fin n → α) (F : (Fin k → α) → E) :
    (∑ ρ : Fin k ↪ Fin n, F (fun i => x (σ (ρ i)))) =
      ∑ ρ : Fin k ↪ Fin n, F (fun i => x (ρ i)) := by
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) σ
  exact Equiv.sum_comp e (fun ρ : Fin k ↪ Fin n => F (fun i => x (ρ i)))

/-- For increasing spectra, it suffices to check the coupling and the
support margins at the two endpoints of a central label interval. -/
theorem outside_ordered_factorialBand_of_boundary_coupling {n : ℕ} {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) {lo hi : Fin n} {R e : ℝ} (he : 0 ≤ e)
    (hLeft : y lo < -R-e) (hRight : R+e < y hi)
    (hCloseLeft : |x lo-y lo| ≤ e) (hCloseRight : |x hi-y hi| ≤ e) :
    ∀ i ∉ Finset.Icc lo hi, R < |x i| ∧ R < |y i| := by
  intro i hiBand
  have hOutside : i < lo ∨ hi < i := by
    rcases lt_or_ge i lo with hlo | hlo
    · exact Or.inl hlo
    rcases lt_or_ge hi i with hhi | hhi
    · exact Or.inr hhi
    exact False.elim (hiBand (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
  have hxLo : x lo < -R := by linarith only [hLeft, (abs_le.mp hCloseLeft).2]
  have hxHi : R < x hi := by linarith only [hRight, (abs_le.mp hCloseRight).1]
  rcases hOutside with hlo | hhi
  · have hxl : x i ≤ x lo := hx hlo.le
    have hyl : y i ≤ y lo := hy hlo.le
    exact ⟨(show R < -x i by linarith only [hxl, hxLo]).trans_le (neg_le_abs _),
      (show R < -y i by linarith only [hyl, hLeft, he]).trans_le (neg_le_abs _)⟩
  · have hxr : x hi ≤ x i := hx hhi.le
    have hyr : y hi ≤ y i := hy hhi.le
    exact ⟨(hxHi.trans_le hxr).trans_le (le_abs_self _),
      (show R < y i by linarith only [hyr, hRight, he]).trans_le (le_abs_self _)⟩

end LevyProbe
