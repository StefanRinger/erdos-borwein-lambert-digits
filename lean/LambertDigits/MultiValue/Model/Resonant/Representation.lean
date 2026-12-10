import LambertDigits.MultiValue.Model.Resonant.Data

/-! # The actual resonant data of any finite common-base value family -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.MultiValue.Model.Resonant.Data

/-- the maximum is taken over the full finite list
of genuine common-base exponents.
-/
def maximumWeight {rank : ℕ} (weight : Fin rank → ℕ) : ℕ := univ.sup weight

/-- every multi-value representation with common
integer-base values is exactly a bounded positive-weight resonant datum.
-/
def ofMultiValue {rank c : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (weight : Fin rank → ℕ) (hc : 2 ≤ c)
    (hweight : ∀ b, 0 < weight b) (hvalue : ∀ b, a b = c ^ weight b) :
    Data c (maximumWeight weight) where
  rank := rank
  values := a
  source := d
  weight := weight
  base_ge_two := hc
  weight_pos := hweight
  weight_le := fun b => Finset.le_sup (f := weight) (mem_univ b)
  value_eq := hvalue

/-- no change of the represented coefficient sequence
is made by the resonant constructor.
-/
theorem ofMultiValue_coeff {rank c : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (weight : Fin rank → ℕ) (hc : 2 ≤ c)
    (hweight : ∀ b, 0 < weight b) (hvalue : ∀ b, a b = c ^ weight b) :
    (ofMultiValue d weight hc hweight hvalue).coeff = d.coeff := rfl

/-- the maximum common-base exponent is positive.
-/
theorem maximumWeight_pos {rank c : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (weight : Fin rank → ℕ) (hc : 2 ≤ c)
    (hweight : ∀ b, 0 < weight b) (hvalue : ∀ b, a b = c ^ weight b) :
    0 < maximumWeight weight :=
  (ofMultiValue d weight hc hweight hvalue).maxWeight_pos

end LambertDigits.MultiValue.Model.Resonant.Data
