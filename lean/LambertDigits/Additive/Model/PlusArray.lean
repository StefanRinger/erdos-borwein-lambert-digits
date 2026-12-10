import LambertDigits.Arithmetic.Model.Array

/-!
# General geometry adapter for the plus array

The existing target lists are already defined for arbitrary model heights.
Here only their geometry adapter is extracted from the existing omega
instance. The four finite counting arguments are used unchanged as
existing theorems; the codegree remains a separate concrete input.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- Geometry of arbitrary plus lists under an established codegree
bound. The initial class and its unchanged cell count remain explicit. -/
theorem geometry_plus_array {S : Type} [Fintype S]
    {ds full : Finset ℕ} {x₀ ell L k m₁ c : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hsub : ds ⊆ full) (hc : 1 ≤ c)
    (sWert : S → ℕ) (κ : S → ℕ → ℕ → ℕ) (retained : S → ℕ → Prop)
    (hbehalten : ∀ s t, retained s t → wordDivisorMultiplicity full (sWert s + t) ≤ m₁)
    (hkograd : ∀ s t t' y y', t ≠ t' →
      ((rawTargetList ds x₀ ell L (sWert s) (κ s) (retained s) t y) ∩
        (rawTargetList ds x₀ ell L (sWert s) (κ s) (retained s) t' y')).card ≤ c)
    (F : ReadField S (ds.card * (ell - x₀)) k)
    (hzul : ∀ s i, F.admissible s i =
      admissibleLists ds x₀ ell L (sWert s) (κ s) (retained s) i.val) :
    Geometry F (ds.card * L) c m₁
      (fun s i => listsMultiplicity ds L (sWert s) (retained s) i.val) := by
  constructor
  · intro s i z hz
    rw [hzul s i] at hz
    obtain ⟨y, rfl⟩ := mem_admissible_lists_iff.mp hz
    rw [card_target_list]
    exact card_raw_target_list_le _ _ _ _ _ _ _ _ _
  · intro s
    simpa only [Fin.sum_univ_eq_sum_range] using
      sum_lists_multiplicity_le ds (range k) L (sWert s) (retained s)
  · intro s i
    exact lists_multiplicity_le_to_deletion hpos hsub L (sWert s) m₁
      (retained s) (hbehalten s) i.val
  · intro s i j hij z hz z' hz'
    rw [hzul s i] at hz
    rw [hzul s j] at hz'
    obtain ⟨y, rfl⟩ := mem_admissible_lists_iff.mp hz
    obtain ⟨y', rfl⟩ := mem_admissible_lists_iff.mp hz'
    unfold targetList
    rw [← encode_list_inter]
    rw [card_encode_list ((inter_subset_left).trans
      (raw_target_list_subset _ _ _ _ _ _ _ _ _))]
    exact hkograd s i.val j.val y y' (fun h => hij (Fin.ext h))
  · exact hc

#print axioms geometry_plus_array

end LambertDigits.Additive.Model
