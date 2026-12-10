import LambertDigits.Partial.OriginalPairs

/-! # Exact bridge from the paper's original residue classes to character tests

The character modulus is `c^(r*R)=(c^r)^R`.  The original zero mark
remains excluded; no positive or nonzero coefficient assumption is added.
-/

noncomputable section
open Finset Filter LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual unit represented
by the original class gamma modulo the exact paper modulus.
-/
def originalClassUnit (_d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R γ : ℕ) (hγ : Nat.Coprime γ c) : (ZMod (c ^ (r * R)))ˣ :=
  ZMod.unitOfCoprime γ (hγ.pow_right (r * R))

/-- Paper: thm:res-partial (Theorem 3.19(ii)), a unit class gamma cannot
be the zero natural representative when c >= 2.
-/
theorem originalClassRepresentativeNonzero (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {γ : ℕ} (hγ : Nat.Coprime γ c) : γ ≠ 0 := by
  intro hzero
  subst γ
  have hc : c = 1 := by simpa using hγ
  have := d.two_le_c
  omega

/-- Paper: thm:res-partial (Theorem 3.19(ii)), exact agreement between
the integer remainder convention and the finite-ring convention.
-/
theorem originalClassIffZMod {r R γ : ℕ} (hγlt : γ < (c ^ r) ^ R)
    (hγ : Nat.Coprime γ c) (n : ℕ) :
    originalClass d r R γ n ↔
      (d.unitMark n : ZMod ((c ^ r) ^ R)) = (γ : ZMod ((c ^ r) ^ R)) := by
  have hγne := originalClassRepresentativeNonzero d hγ
  have hrem : (γ : ℤ) % ((c ^ r) ^ R : ℕ) = γ :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hγlt)
  rw [← Int.cast_natCast γ, ZMod.intCast_eq_intCast_iff', hrem]
  unfold originalClass
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro hz
    rw [hz, Int.zero_emod] at h
    exact hγne (by exact_mod_cast h.symm)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the character test uses
R'=r*R, exactly the paper's original modulus B^R.
-/
theorem originalClassIffUnit {r R γ : ℕ} (hγlt : γ < (c ^ r) ^ R)
    (hγ : Nat.Coprime γ c) (n : ℕ) :
    originalClass d r R γ n ↔
      (d.unitMark n : ZMod (c ^ (r * R))) =
        (originalClassUnit d r R γ hγ : ZMod (c ^ (r * R))) := by
  simp only [originalClassUnit, ZMod.coe_unitOfCoprime]
  rw [Nat.pow_mul]
  exact originalClassIffZMod d hγlt hγ n

end LambertDigits.Partial
