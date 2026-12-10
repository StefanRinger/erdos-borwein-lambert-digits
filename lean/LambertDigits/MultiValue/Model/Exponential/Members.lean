import LambertDigits.MultiValue.Model.Exponential.RoughSites

/-! # The actual arithmetic member test for all classes

Membership is fixed by the common decoded
remainder and by roughness. Typicality of the independent reference
counts is imposed separately when cards are selected.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential
namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- The actual decoded coefficient has all bounded outside exponents,
with the unchanged, possibly signed exceptional factor. -/
def PaperMember (Y s : ℕ) (w : C.Remainder Y s) (center : Fin rank → ℤ) (L0 : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) : Prop :=
  RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ)) ∧
    ∃ e : Fin rank → ℤ,
      C.coefficient Y s w r j = (d.coeff 1 : ℝ) * (∏ b, (a b : ℝ) ^ e b) ∧
        ∀ b, |e b - center b| ≤ (L0 : ℤ)

/-- The same physical read site belongs to only one row and position.
All class coordinates at that site may therefore be moved together. -/
theorem paperMember_unshared {Y s : ℕ} {w : C.Remainder Y s}
    {center : Fin rank → ℤ} {L0 : ℕ}
    {r : C.Dilation Y} {j : ↥(Ioc 0 (C.J Y))}
    (hm : C.PaperMember Y s w center L0 r j)
    (r' : C.Dilation Y) (j' : ↥(Ioc 0 (C.J Y)))
    (hsite : C.site Y s r' j' = C.site Y s r j) : r' = r ∧ j' = j :=
  C.rough_site_unshared Y s r j hm.1 r' j' hsite

end ModelData

/-- The signed exceptional constant of the actual coefficient sequence
is nonzero, including when some higher exceptional factors vanish. -/
theorem exceptional_constant_ne_zero {rank : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) : (d.coeff 1 : ℝ) ≠ 0 := by
  rw [d.coeff_one, Int.cast_prod]
  exact prod_ne_zero_iff.mpr (fun p hp => Int.cast_ne_zero.mpr (d.H_zero p hp))

#print axioms ModelData.paperMember_unshared
#print axioms exceptional_constant_ne_zero

end LambertDigits.MultiValue.Model.Exponential
