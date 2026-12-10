import LambertDigits.Arithmetic.Model.ModelAtomLaws

/-!
# Exact mass of the independent reference atoms

Each admissible prime row is zero or
a unit vector, with reference mass 1−R/p or 1/p, respectively.
The full product is therefore V/D_c. Invalid rows have mass zero.
This concerns only the constructed reference law, not an equality
for the arithmetic atom mass.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelLargeAtoms

open ModelOnePrime DiscreteDistribution

variable {I J : Type} [Fintype I] [Fintype J]

/-- The exact support of a categorical prime indicator. -/
def admissibleRow (v : I → ℕ) : Prop := v = 0 ∨ ∃ i, v = unit i

/-- The product of non-hit factors over exactly the zero rows. -/
def zeroProduct (p : J → ℝ) (v : J → I → ℕ) : ℝ :=
  ∏ j ∈ univ.filter (fun j => v j = 0), (1 - (Fintype.card I : ℝ) / p j)

theorem zero_product_eq_prod_ite (p : J → ℝ) (v : J → I → ℕ) :
    zeroProduct p v =
      ∏ j, if v j = 0 then 1 - (Fintype.card I : ℝ) / p j else 1 := by
  exact Finset.prod_filter (fun j => v j = 0)
    (fun j => 1 - (Fintype.card I : ℝ) / p j)

theorem categorical_mass_eq_zero_factor_div_core_factor (p : ℝ) (v : I → ℕ)
    (hv : admissibleRow v) :
    categoricalMass p⁻¹ v =
      (if v = 0 then 1 - (Fintype.card I : ℝ) / p else 1) / coreFactor p v := by
  rcases hv with rfl | ⟨i, rfl⟩
  · simp [categorical_mass_zero, coreFactor, div_eq_mul_inv]
  · simp only [categorical_mass_unit, coreFactor, unit_ne_zero, if_false, one_div]

theorem categorical_mass_eq_zero_of_invalid (p : ℝ) (v : I → ℕ)
    (hv : ¬admissibleRow v) : categoricalMass p⁻¹ v = 0 := by
  apply categorical_mass_otherwise
  · intro hz
    exact hv (Or.inl hz)
  · intro i hi
    exact hv (Or.inr ⟨i, hi⟩)

/-- The literal reference form V/D_c for each admissible atom matrix. -/
theorem reference_mass_eq_zero_product_div_core (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (v : J → I → ℕ)
    (hv : ∀ j, admissibleRow (v j)) :
    (referenceLaw p hp hR).mass v = zeroProduct p v / core p v := by
  change (∏ j, categoricalMass (p j)⁻¹ (v j)) = _
  calc
    _ = ∏ j, (if v j = 0 then 1 - (Fintype.card I : ℝ) / p j else 1) /
        coreFactor (p j) (v j) :=
      prod_congr rfl (fun j _ => categorical_mass_eq_zero_factor_div_core_factor
        (p j) (v j) (hv j))
    _ = _ := by rw [prod_div_distrib, ← zero_product_eq_prod_ite]; rfl

/-- A single invalid row forces reference mass exactly zero. -/
theorem reference_mass_eq_zero_of_invalid_row (p : J → ℝ)
    (hp : ∀ j, 1 ≤ p j) (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1)
    (v : J → I → ℕ) (hv : ∃ j, ¬admissibleRow (v j)) :
    (referenceLaw p hp hR).mass v = 0 := by
  change (∏ j, categoricalMass (p j)⁻¹ (v j)) = 0
  obtain ⟨j, hj⟩ := hv
  exact prod_eq_zero_iff.mpr ⟨j, mem_univ j,
    categorical_mass_eq_zero_of_invalid (p j) (v j) hj⟩

/-- The atom mass form is total even without an admissibility hypothesis. -/
theorem reference_mass_eq_ite (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (v : J → I → ℕ) :
    (referenceLaw p hp hR).mass v =
      if ∀ j, admissibleRow (v j) then zeroProduct p v / core p v else 0 := by
  by_cases hv : ∀ j, admissibleRow (v j)
  · rw [if_pos hv]
    exact reference_mass_eq_zero_product_div_core p hp hR v hv
  · rw [if_neg hv]
    exact reference_mass_eq_zero_of_invalid_row p hp hR v (not_forall.mp hv)

theorem core_pos (p : J → ℝ) (hp : ∀ j, 0 < p j) (v : J → I → ℕ) :
    0 < core p v := by
  apply prod_pos
  intro j _
  unfold coreFactor
  split_ifs
  · exact zero_lt_one
  · exact hp j

theorem zero_product_nonneg (p : J → ℝ)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (v : J → I → ℕ) :
    0 ≤ zeroProduct p v :=
  prod_nonneg (fun j _ => sub_nonneg.mpr (hR j))

#print axioms reference_mass_eq_zero_product_div_core
#print axioms reference_mass_eq_zero_of_invalid_row

end LambertDigits.Arithmetic.Model.ModelLargeAtoms

namespace LambertDigits.Arithmetic.Model.ModelImport

open ModelLargeAtoms

/-- The exact appendix formula for the actual independent prime residue
class model. Its denominator is the same core as in the large-atom cutoff. -/
theorem reference_prime_patterns_mass_eq_v_div_core (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    (referencePrimePatternsLaw T P hpos).mass v =
      (∏ p ∈ univ.filter (fun p : ↥P => v p = 0),
        (1 - (T.card : ℝ) / (p.val : ℝ))) /
      core (fun p : ↥P => (p.val : ℝ)) v := by
  rw [reference_prime_patterns_eq_categorical T P hpos hdiam]
  rw [reference_mass_eq_zero_product_div_core _ _ _ v hv]
  simp only [zeroProduct, Offset, Fintype.card_coe]

theorem reference_prime_patterns_mass_eq_zero_of_invalid_row (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : ∃ p, ¬admissibleRow (v p)) :
    (referencePrimePatternsLaw T P hpos).mass v = 0 := by
  rw [reference_prime_patterns_eq_categorical T P hpos hdiam]
  exact reference_mass_eq_zero_of_invalid_row _ _ _ v hv

#print axioms reference_prime_patterns_mass_eq_v_div_core
#print axioms reference_prime_patterns_mass_eq_zero_of_invalid_row

end LambertDigits.Arithmetic.Model.ModelImport
