import LambertDigits.NumberFields.Galois.ResonanceLists
import LambertDigits.NumberFields.Binary.Law.ResonancePrimeParts
import LambertDigits.Additive.Model.TameField

/-! # Deterministic geometry of the actual partially active array -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The original deletion rules imply the entire finite geometry, with the
correct exceptional constant and the actual local exponent E(A/a). -/
theorem geometry_partially_active_array {S : Type} [Fintype S]
    {r C D x₀ ell L k m₁ B₁ : ℕ} (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {ds full : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (hbound : ∀ a ∈ ds, a ≤ D) (hsub : ds ⊆ full)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D)
    (sValue : S → ℕ) (good : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (haA : ∀ s a, a ∈ ds → ∀ v, a ∣ sValue s + v → a ∣ A s v)
    (F : ReadField S (ds.card * (r * ell - r * x₀)) k)
    (hzul : ∀ s i, F.admissible s i =
      PureLists.alphabet r ds x₀ ell L (sValue s)
        (fun a v => d.exponent (A s v / a))
        (arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) :
    Geometry F (ds.card * L) (2 * (d.initialExponent + C * B₁) + 1) m₁
      (fun s i => listsMultiplicity ds L (sValue s)
        (arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) := by
  apply PureLists.geometry_of_split hr hpos sValue
    (fun s a v => d.exponent (A s v / a))
    (fun s => arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
    (fun s v => d.largeExponent D (A s v))
    (fun s a v => d.smallExponent D (A s v / a)) F _ hzul
  · intro s i
    exact le_rfl
  · intro s
    simpa only [Fin.sum_univ_eq_sum_range] using sum_lists_multiplicity_le ds (range k) L
      (sValue s) (arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
  · intro s i
    exact lists_multiplicity_le_to_deletion hpos hsub L (sValue s) m₁
      (arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
      (fun v hv => hv.2.1) i.val
  · intro s a ha v hv hav
    exact d.exponent_div_split (hA s v) (hpos a ha) (haA s a ha v hav) (hbound a ha) hS
  · intro s a ha v hv hav
    have hh := d.smallExponent_div_le (hA s v) (haA s a ha v hav) hS
    have hmul : d.C * (smallOmega D (A s v) : ℝ) ≤ (C : ℝ) * B₁ :=
      mul_le_mul hC (by exact_mod_cast hv.2.2) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
    have hb : (d.smallExponent D (A s v / a) : ℝ) ≤ d.initialExponent + C * B₁ :=
      hh.trans (add_le_add le_rfl hmul)
    exact_mod_cast hb

#print axioms geometry_partially_active_array

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
