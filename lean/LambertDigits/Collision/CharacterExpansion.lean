import LambertDigits.Collision.TestFunctions
import LambertDigits.Digits.Laws.Assumptions
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Character expansion of a binary mark class

The class indicators have an
expansion in Dirichlet characters whose absolute coefficients sum to
one. Together with the test function module, this adapts the marked
test functions actually used to the correlation theorem.

The required complex roots of unity are obtained from the explicit
exponential formula in Mathlib. No statement about the arithmetic
distribution of marks and no literature assumption is used here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

private instance complexEnoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- The Fourier coefficients of the class of a unit. -/
def characterCoefficient {q : ℕ} (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) / (q.totient : ℂ)

theorem character_expansion {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x : ZMod q) :
    (if x = (a : ZMod q) then 1 else 0 : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, characterCoefficient a χ * χ x := by
  have hden : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q.totient)
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit x
  rw [ZMod.inv_coe_unit] at horth
  symm
  calc
    _ = (∑ χ : DirichletCharacter ℂ q,
          χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * χ x) / (q.totient : ℂ) := by
      simp only [characterCoefficient, Finset.sum_div]
      apply sum_congr rfl
      intro χ hχ
      ring
    _ = _ := by
      rw [horth]
      by_cases hx : x = (a : ZMod q)
      · simp [hx, hden]
      · simp [hx, Ne.symm hx]

@[simp] theorem norm_characterCoefficient {q : ℕ} (a : (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ q) :
    ‖characterCoefficient a χ‖ = 1 / (q.totient : ℝ) := by
  simp only [characterCoefficient, norm_div, DirichletCharacter.unit_norm_eq_one,
    Complex.norm_natCast]

/-- No factor counting the characters occurs in the imported estimate. -/
theorem characterCoefficient_norm_sum {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, ‖characterCoefficient a χ‖) = 1 := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hden : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q.totient)
  simp only [norm_characterCoefficient, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp

theorem characterCoefficient_pair_norm_sum {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
      ‖characterCoefficient a χ * characterCoefficient a ψ‖) = 1 := by
  simp only [norm_mul, ← Finset.mul_sum, characterCoefficient_norm_sum, mul_one]

/-- The existing odd residue class is a unit modulo `2^R`. -/
def markResidueUnit {R : ℕ} (γ : LambertDigits.Digits.Laws.OddResidue R) : (ZMod (2 ^ R))ˣ :=
  ZMod.unitOfCoprime γ.val.val (γ.property.coprime_two_right.pow_right R)

@[simp] theorem coe_markResidueUnit {R : ℕ} (γ : LambertDigits.Digits.Laws.OddResidue R) :
    (markResidueUnit γ : ZMod (2 ^ R)) = (γ.val.val : ZMod (2 ^ R)) := by
  simp only [markResidueUnit, ZMod.coe_unitOfCoprime]

/-- The class indicator uses exactly the congruence equality of the common
collision definition. For τ, the support is full on positive sources. -/
def markClassIndicator (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (n : ℕ) : ℂ :=
  if LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val then 1 else 0

theorem markClassIndicator_character_expansion (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (n : ℕ) :
    markClassIndicator R γ n =
      ∑ χ : DirichletCharacter ℂ (2 ^ R),
        characterCoefficient (markResidueUnit γ) χ * χ (LambertDigits.Digits.Laws.markU n : ZMod (2 ^ R)) := by
  simpa only [markClassIndicator, coe_markResidueUnit,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt γ.val.isLt] using
      character_expansion (markResidueUnit γ) (LambertDigits.Digits.Laws.markU n : ZMod (2 ^ R))

theorem markClassIndicator_twisted_expansion (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (θ : ℝ) (n : ℕ) :
    markClassIndicator R γ n * ePhase (θ * (LambertDigits.Digits.Laws.vTau n : ℝ)) =
      ∑ χ : DirichletCharacter ℂ (2 ^ R),
        characterCoefficient (markResidueUnit γ) χ * tauCharacterTest χ θ n := by
  rw [markClassIndicator_character_expansion, Finset.sum_mul]
  apply sum_congr rfl
  intro χ hχ
  simp only [tauCharacterTest, mul_assoc]

#print axioms character_expansion
#print axioms characterCoefficient_norm_sum
#print axioms characterCoefficient_pair_norm_sum
#print axioms markClassIndicator_twisted_expansion

end LambertDigits.Collision
