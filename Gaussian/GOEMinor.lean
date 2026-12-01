module

public import Gaussian.GOE
import Mathlib.Probability.Independence.Basic

/-! Principal coordinate restriction and normalization of GOE minors. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- `gapscorrelations`: the semicircle scale at the origin for the normalized GOE. -/
theorem semicircleDensity_zero : semicircleDensity 0 = 1 / Real.pi := by
  have h : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [semicircleDensity, h]
  field_simp

/-- `eta0rregular`: restrict an upper-triangle index along an increasing vertex embedding. -/
def upperIndexEmbedding {m n : ℕ} (f : Fin m ↪o Fin n) : UpperIndex m ↪ UpperIndex n where
  toFun i := ⟨(f i.1.1, f i.1.2), f.monotone i.2⟩
  inj' := fun _ _ h => Subtype.ext (Prod.ext
    (f.injective (congrArg (fun z : UpperIndex n => z.1.1) h))
    (f.injective (congrArg (fun z : UpperIndex n => z.1.2) h)))

/-- `eta0rregular`: the upper entries of a principal compression. -/
def principalUpperEntries {m n : ℕ} (f : Fin m ↪o Fin n) (x : UpperEntries n) : UpperEntries m :=
  fun i => x (upperIndexEmbedding f i)

@[fun_prop]
theorem continuous_principalUpperEntries {m n : ℕ} (f : Fin m ↪o Fin n) :
    Continuous (principalUpperEntries f) :=
  continuous_pi fun _ => continuous_apply _

/-- `eta0rregular`: restricting upper coordinates commutes with the symmetric fill. -/
theorem symmetricFill_principalUpperEntries {m n : ℕ} (f : Fin m ↪o Fin n) (x : UpperEntries n) :
    symmetricFill (principalUpperEntries f x) = (symmetricFill x).submatrix f f := by
  ext i j
  rcases le_total i j with h | h
  · simp [symmetricFill, principalUpperEntries, upperIndexEmbedding, min_eq_left h, max_eq_right h,
      min_eq_left (f.monotone h), max_eq_right (f.monotone h)]
    rfl
  · simp [symmetricFill, principalUpperEntries, upperIndexEmbedding, min_eq_right h, max_eq_left h,
      min_eq_right (f.monotone h), max_eq_left (f.monotone h)]
    rfl

private theorem map_principalUpperEntries_standardGaussian {m n : ℕ} (f : Fin m ↪o Fin n) :
    (Measure.pi fun _ : UpperIndex n => gaussianReal 0 1).map (principalUpperEntries f) =
      Measure.pi fun _ : UpperIndex m => gaussianReal 0 1 := by
  let μ := fun _ : UpperIndex n => gaussianReal 0 1
  let e := upperIndexEmbedding f
  have hind : iIndepFun (fun j (x : UpperEntries n) => x j) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hπ := (hind.precomp e.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  change (Measure.pi μ).map (fun x i => x (e i)) = _
  rw [hπ]
  congr 1
  funext i
  exact (measurePreserving_eval μ (e i)).map_eq

/-- `universalityperturbation3`: the rescaled principal compression has exactly the
standard GOE law in the smaller dimension. -/
theorem goe_map_rescaledPrincipal {m n : ℕ} (hm : 0 < m) (f : Fin m ↪o Fin n) :
    (goe n).map (fun x => Real.sqrt ((n : ℝ) / m) • principalUpperEntries f x) = goe m := by
  have hn : 0 < n := hm.trans_le (by simpa using Fintype.card_le_of_embedding f.toEmbedding)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [goe_eq_map_standardGaussian n, goe_eq_map_standardGaussian m,
    Measure.map_map (by fun_prop) (by fun_prop), ← map_principalUpperEntries_standardGaussian f,
    Measure.map_map (by fun_prop) (continuous_principalUpperEntries f).measurable]
  congr 1
  funext x i
  let d (j : UpperIndex m) := if j.1.1 = j.1.2 then Real.sqrt 2 else 1
  let e := upperIndexEmbedding f
  change Real.sqrt ((n : ℝ) / m) * ((Real.sqrt n)⁻¹ *
      ((if f i.1.1 = f i.1.2 then Real.sqrt 2 else 1) * x (e i))) =
    (Real.sqrt m)⁻¹ * (d i * x (e i))
  simp only [f.injective.eq_iff]
  change Real.sqrt ((n : ℝ) / m) * ((Real.sqrt n)⁻¹ * (d i * x (e i))) = _
  rw [← mul_assoc, Real.sqrt_div hn₀.le]
  congr 1
  field_simp [(Real.sqrt_pos.mpr hm₀).ne', (Real.sqrt_pos.mpr hn₀).ne']

end LevyProbe
