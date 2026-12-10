import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq

/-!
# Affine residue classes in an arbitrary progression

For `p ∤ Q`, every integer shift selects exactly one residue class of the
progression index. Pairwise incongruent shifts give distinct residue
classes. The source index remains an element of ℕ; the initial point
and shifts may be arbitrary integers.
-/

noncomputable section

namespace LambertDigits.Sieve.AffineResidueClasses

variable {I : Type*}

/-- The uniquely forbidden residue class of the progression index. -/
def site (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ) (i : I) : Fin p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime Q hPQ.symm
  exact ⟨((u⁻¹ : (ZMod p)ˣ) * (-((a + h i : ℤ) : ZMod p))).val,
    ZMod.val_lt _⟩

/-- The representative is exactly a zero of the affine expression. -/
theorem divisible_iff (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ) (j : ℕ) (i : I) :
    (p : ℤ) ∣ a + (Q : ℤ) * (j : ℤ) + h i ↔
      j % p = (site p Q hp hPQ a h i).val := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime Q hPQ.symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  change (a : ZMod p) + (Q : ZMod p) * (j : ZMod p) + (h i : ZMod p) = 0 ↔
    j % p = ((u⁻¹ : (ZMod p)ˣ) * (-((a + h i : ℤ) : ZMod p))).val
  rw [← ZMod.val_natCast p j, (ZMod.val_injective p).eq_iff]
  rw [Units.eq_inv_mul_iff_mul_eq]
  change (a : ZMod p) + (Q : ZMod p) * (j : ZMod p) + (h i : ZMod p) = 0 ↔
    (Q : ZMod p) * (j : ZMod p) = -((a + h i : ℤ) : ZMod p)
  rw [eq_neg_iff_add_eq_zero]
  simp only [Int.cast_add, add_comm, add_left_comm, add_assoc]

/-- The congruence form of the same exact characterization. -/
theorem divisible_iff_mod_eq (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ) (j : ℕ) (i : I) :
    (p : ℤ) ∣ a + (Q : ℤ) * (j : ℤ) + h i ↔
      Nat.ModEq p j (site p Q hp hPQ a h i).val := by
  rw [divisible_iff p Q hp hPQ a h j i]
  change j % p = _ ↔ j % p = _ % p
  rw [Nat.mod_eq_of_lt (site p Q hp hPQ a h i).isLt]

/-- The defined residue class is indeed a zero. -/
theorem site_satisfies (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ) (i : I) :
    (p : ℤ) ∣ a + (Q : ℤ) * ((site p Q hp hPQ a h i).val : ℤ) + h i := by
  apply (divisible_iff p Q hp hPQ a h _ i).mpr
  exact Nat.mod_eq_of_lt (site p Q hp hPQ a h i).isLt

/-- Incongruence of the original shifts gives injectivity of the forbidden
classes, even for an infinite index type. -/
theorem site_injective (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ)
    (hincon : ∀ i k, i ≠ k → ¬Int.ModEq (p : ℤ) (h i) (h k)) :
    Function.Injective (site p Q hp hPQ a h) := by
  intro i k hik
  by_contra hne
  apply hincon i k hne
  apply Int.modEq_iff_dvd.mpr
  have hi := site_satisfies p Q hp hPQ a h i
  have hk := site_satisfies p Q hp hPQ a h k
  rw [hik] at hi
  simpa only [add_sub_add_left_eq_sub] using dvd_sub hk hi

/-- Bundled interface for the CRT sieve comparison. -/
theorem exists_injective_residue_classes (p Q : ℕ) (hp : p.Prime) (hPQ : p.Coprime Q)
    (a : ℤ) (h : I → ℤ)
    (hincon : ∀ i k, i ≠ k → ¬Int.ModEq (p : ℤ) (h i) (h k)) :
    ∃ r : I → Fin p, Function.Injective r ∧
      ∀ (j : ℕ) (i : I),
        (p : ℤ) ∣ a + (Q : ℤ) * (j : ℤ) + h i ↔ j % p = (r i).val :=
  ⟨site p Q hp hPQ a h, site_injective p Q hp hPQ a h hincon,
    divisible_iff p Q hp hPQ a h⟩

#print axioms divisible_iff
#print axioms divisible_iff_mod_eq
#print axioms site_injective
#print axioms exists_injective_residue_classes

end LambertDigits.Sieve.AffineResidueClasses
