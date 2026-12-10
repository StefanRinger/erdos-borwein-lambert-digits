import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Jacobi character at a fixed discriminant modulus

Arithmetic helpers for the quadratic character bridge in Corollaries. The later field-to-discriminant identification is separate.
-/

noncomputable section
open scoped Classical

namespace LambertDigits.Partial

/-- Auxiliary modulus for the arithmetic proof of Paper:
cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7),. No claim of minimal conductor is made.
-/
def quadraticJacobiModulus (Δ : ℤ) : ℕ := 4 * Δ.natAbs

/-- The fixed Jacobi modulus is positive for a nonzero discriminant. -/
theorem quadraticJacobiModulusPositive {Δ : ℤ} (hΔ : Δ ≠ 0) :
    0 < quadraticJacobiModulus Δ := by
  have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  unfold quadraticJacobiModulus
  omega

/-- The fixed Jacobi modulus exceeds one. -/
theorem quadraticJacobiModulusOneLt {Δ : ℤ} (hΔ : Δ ≠ 0) :
    1 < quadraticJacobiModulus Δ := by
  have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  unfold quadraticJacobiModulus
  omega

/-- Two divides the fixed Jacobi modulus. -/
theorem quadraticJacobiModulusTwoDvd (Δ : ℤ) :
    2 ∣ quadraticJacobiModulus Δ := by
  refine ⟨2 * Δ.natAbs, ?_⟩
  simp only [quadraticJacobiModulus]
  ring

/-- The absolute discriminant divides the fixed Jacobi modulus. -/
theorem quadraticJacobiModulusAbsDvd (Δ : ℤ) :
    Δ.natAbs ∣ quadraticJacobiModulus Δ := by
  refine ⟨4, ?_⟩
  simp only [quadraticJacobiModulus]
  ring

/-- Every natural number coprime to the fixed Jacobi modulus is odd. -/
theorem quadraticJacobiCoprimeOdd {Δ : ℤ} {n : ℕ}
    (hn : Nat.Coprime n (quadraticJacobiModulus Δ)) : Odd n := by
  exact Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (quadraticJacobiModulusTwoDvd Δ) hn)

/-- The natural representative of a modular unit is coprime to the discriminant. -/
theorem quadraticJacobiUnitGcd (Δ : ℤ)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) :
    Int.gcd Δ (u : ZMod (quadraticJacobiModulus Δ)).val = 1 := by
  have hc := ZMod.val_coe_unit_coprime u
  have hd : Nat.Coprime (u : ZMod (quadraticJacobiModulus Δ)).val Δ.natAbs :=
    Nat.Coprime.of_dvd_right (quadraticJacobiModulusAbsDvd Δ) hc
  change Nat.gcd Δ.natAbs (u : ZMod (quadraticJacobiModulus Δ)).val = 1
  exact hd.symm

/-- The natural representative of a modular unit is odd. -/
theorem quadraticJacobiUnitOdd (Δ : ℤ)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) :
    Odd (u : ZMod (quadraticJacobiModulus Δ)).val :=
  quadraticJacobiCoprimeOdd (ZMod.val_coe_unit_coprime u)

/-- The natural representative of a modular unit is nonzero. -/
theorem quadraticJacobiUnitValNonzero (Δ : ℤ)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) :
    (u : ZMod (quadraticJacobiModulus Δ)).val ≠ 0 := by
  obtain ⟨k, hk⟩ := quadraticJacobiUnitOdd Δ u
  omega

/-- A unit representative has Jacobi value whose square is one. -/
theorem quadraticJacobiUnitSquare (Δ : ℤ)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) :
    jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val *
      jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val = 1 := by
  simpa only [pow_two] using jacobiSym.sq_one (quadraticJacobiUnitGcd Δ u)

/-- The nonzero Jacobi value on a unit, bundled as an integer unit. -/
def quadraticJacobiUnit (Δ : ℤ)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) : ℤˣ where
  val := jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val
  inv := jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val
  val_inv := quadraticJacobiUnitSquare Δ u
  inv_val := quadraticJacobiUnitSquare Δ u

/-- Multiplicativity uses Jacobi periodicity before reducing the product
of the two odd unit representatives. -/
def quadraticJacobiUnitHom (Δ : ℤ) (hΔ : Δ ≠ 0) :
    (ZMod (quadraticJacobiModulus Δ))ˣ →* ℤˣ where
  toFun := quadraticJacobiUnit Δ
  map_one' := by
    apply Units.ext
    change jacobiSym Δ (1 : ZMod (quadraticJacobiModulus Δ)).val = 1
    rw [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (quadraticJacobiModulusOneLt hΔ), jacobiSym.one_right]
  map_mul' u v := by
    apply Units.ext
    change jacobiSym Δ
        ((u * v : (ZMod (quadraticJacobiModulus Δ))ˣ) :
          ZMod (quadraticJacobiModulus Δ)).val =
      jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val *
        jacobiSym Δ (v : ZMod (quadraticJacobiModulus Δ)).val
    rw [Units.val_mul, ZMod.val_mul]
    change jacobiSym Δ
        ((u : ZMod (quadraticJacobiModulus Δ)).val *
          (v : ZMod (quadraticJacobiModulus Δ)).val % (4 * Δ.natAbs)) = _
    rw [← jacobiSym.mod_right Δ
        ((quadraticJacobiUnitOdd Δ u).mul (quadraticJacobiUnitOdd Δ v)),
      jacobiSym.mul_right' Δ (quadraticJacobiUnitValNonzero Δ u)
        (quadraticJacobiUnitValNonzero Δ v)]

/-- Jacobi on units, extended by zero to nonunits. -/
def quadraticJacobiIntegerCharacter (Δ : ℤ) (hΔ : Δ ≠ 0) :
    DirichletCharacter ℤ (quadraticJacobiModulus Δ) :=
  MulChar.ofUnitHom (quadraticJacobiUnitHom Δ hΔ)

/-- The zero extension retains the Jacobi value on every unit. -/
theorem quadraticJacobiIntegerCharacterUnit (Δ : ℤ) (hΔ : Δ ≠ 0)
    (u : (ZMod (quadraticJacobiModulus Δ))ˣ) :
    quadraticJacobiIntegerCharacter Δ hΔ u =
      jacobiSym Δ (u : ZMod (quadraticJacobiModulus Δ)).val := by
  exact MulChar.ofUnitHom_coe (quadraticJacobiUnitHom Δ hΔ) u

/-- The integer character agrees with the Jacobi symbol on unit residues. -/
theorem quadraticJacobiIntegerCharacterOfIsUnit (Δ : ℤ) (hΔ : Δ ≠ 0)
    (a : ZMod (quadraticJacobiModulus Δ)) (ha : IsUnit a) :
    quadraticJacobiIntegerCharacter Δ hΔ a = jacobiSym Δ a.val := by
  obtain ⟨u, rfl⟩ := ha
  exact quadraticJacobiIntegerCharacterUnit Δ hΔ u

/-- The integer character takes only the values zero, one and minus one. -/
theorem quadraticJacobiIntegerCharacterQuadratic (Δ : ℤ) (hΔ : Δ ≠ 0) :
    (quadraticJacobiIntegerCharacter Δ hΔ).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · rw [quadraticJacobiIntegerCharacterOfIsUnit Δ hΔ a ha]
    exact jacobiSym.trichotomy Δ a.val
  · exact Or.inl (MulChar.map_nonunit _ ha)

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7),; fixed complex-valued
quadratic character used by the arithmetic bridge.
-/
def quadraticJacobiCharacter (Δ : ℤ) (hΔ : Δ ≠ 0) :
    DirichletCharacter ℂ (quadraticJacobiModulus Δ) :=
  (quadraticJacobiIntegerCharacter Δ hΔ).ringHomComp (Int.castRingHom ℂ)

/-- The complex character is quadratic after canonical integer casting. -/
theorem quadraticJacobiCharacterQuadratic (Δ : ℤ) (hΔ : Δ ≠ 0) :
    (quadraticJacobiCharacter Δ hΔ).IsQuadratic :=
  (quadraticJacobiIntegerCharacterQuadratic Δ hΔ).comp (Int.castRingHom ℂ)

/-- On any coprime natural number, the character is the unreduced Jacobi symbol. -/
theorem quadraticJacobiCharacterNatValue (Δ : ℤ) (hΔ : Δ ≠ 0)
    (n : ℕ) (hn : Nat.Coprime n (quadraticJacobiModulus Δ)) :
    quadraticJacobiCharacter Δ hΔ (n : ZMod (quadraticJacobiModulus Δ)) =
      (jacobiSym Δ n : ℂ) := by
  change (quadraticJacobiIntegerCharacter Δ hΔ
      (n : ZMod (quadraticJacobiModulus Δ)) : ℂ) = _
  rw [quadraticJacobiIntegerCharacterOfIsUnit Δ hΔ _
      ((ZMod.isUnit_iff_coprime n _).mpr hn), ZMod.val_natCast]
  exact congrArg (fun z : ℤ => (z : ℂ))
    (jacobiSym.mod_right Δ (quadraticJacobiCoprimeOdd hn)).symm

/-- At a prime coprime to its fixed modulus, the character is the Legendre symbol. -/
theorem quadraticJacobiCharacterPrimeValue (Δ : ℤ) (hΔ : Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : Nat.Coprime p (quadraticJacobiModulus Δ)) :
    quadraticJacobiCharacter Δ hΔ (p : ZMod (quadraticJacobiModulus Δ)) =
      (legendreSym p Δ : ℂ) := by
  rw [quadraticJacobiCharacterNatValue Δ hΔ p hp,
    jacobiSym.legendreSym.to_jacobiSym]

/-- The discriminant is nonzero modulo every prime coprime to the fixed modulus. -/
theorem quadraticJacobiPrimeDiscriminantNonzero {Δ : ℤ}
    (p : ℕ) [Fact p.Prime] (hp : Nat.Coprime p (quadraticJacobiModulus Δ)) :
    (Δ : ZMod p) ≠ 0 := by
  have hc : Nat.Coprime p Δ.natAbs :=
    Nat.Coprime.of_dvd_right (quadraticJacobiModulusAbsDvd Δ) hp
  have hnd : ¬ p ∣ Δ.natAbs := (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hc
  intro hz
  exact hnd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp hz))

/-- Paper: cor:galois-ternary (Corollary G.6) and
cor:galois-pure-resonance (Corollary G.7),; the character plus condition
is exactly the quadratic discriminant condition at every good prime.
-/
theorem quadraticJacobiCharacterPrimeOneIff (Δ : ℤ) (hΔ : Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : Nat.Coprime p (quadraticJacobiModulus Δ)) :
    (quadraticJacobiCharacter Δ hΔ (p : ZMod (quadraticJacobiModulus Δ)) = 1 ↔
      IsSquare (Δ : ZMod p)) := by
  rw [quadraticJacobiCharacterPrimeValue Δ hΔ p hp]
  constructor
  · intro h
    have hleg : legendreSym p Δ = 1 := by exact_mod_cast h
    exact (legendreSym.eq_one_iff p (quadraticJacobiPrimeDiscriminantNonzero p hp)).mp hleg
  · intro h
    rw [(legendreSym.eq_one_iff p
      (quadraticJacobiPrimeDiscriminantNonzero p hp)).mpr h]
    norm_num

/-- Fixed modulus, a quadratic character, and the exact residue-square
criterion outside an explicit finite bound. This is Q3 only: the relation
to the splitting of actual prime ideals is still Q1/Q2. -/
theorem existsQuadraticJacobiCharacter (Δ : ℤ) (hΔ : Δ ≠ 0) :
    ∃ χ : DirichletCharacter ℂ (quadraticJacobiModulus Δ), χ.IsQuadratic ∧
      ∀ p : ℕ, p.Prime → quadraticJacobiModulus Δ < p →
        (χ (p : ZMod (quadraticJacobiModulus Δ)) = 1 ↔ IsSquare (Δ : ZMod p)) := by
  refine ⟨quadraticJacobiCharacter Δ hΔ, quadraticJacobiCharacterQuadratic Δ hΔ, ?_⟩
  intro p hp hlarge
  letI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p (quadraticJacobiModulus Δ) :=
    (hp.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt (quadraticJacobiModulusPositive hΔ) hlarge)
  exact quadraticJacobiCharacterPrimeOneIff Δ hΔ p hcop

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticJacobiModulusPositive
#print axioms LambertDigits.Partial.quadraticJacobiModulusOneLt
#print axioms LambertDigits.Partial.quadraticJacobiModulusTwoDvd
#print axioms LambertDigits.Partial.quadraticJacobiModulusAbsDvd
#print axioms LambertDigits.Partial.quadraticJacobiCoprimeOdd
#print axioms LambertDigits.Partial.quadraticJacobiUnitGcd
#print axioms LambertDigits.Partial.quadraticJacobiUnitOdd
#print axioms LambertDigits.Partial.quadraticJacobiUnitValNonzero
#print axioms LambertDigits.Partial.quadraticJacobiUnitSquare
#print axioms LambertDigits.Partial.quadraticJacobiIntegerCharacterUnit
#print axioms LambertDigits.Partial.quadraticJacobiIntegerCharacterOfIsUnit
#print axioms LambertDigits.Partial.quadraticJacobiIntegerCharacterQuadratic
#print axioms LambertDigits.Partial.quadraticJacobiCharacterQuadratic
#print axioms LambertDigits.Partial.quadraticJacobiCharacterNatValue
#print axioms LambertDigits.Partial.quadraticJacobiCharacterPrimeValue
#print axioms LambertDigits.Partial.quadraticJacobiPrimeDiscriminantNonzero
#print axioms LambertDigits.Partial.quadraticJacobiCharacterPrimeOneIff
#print axioms LambertDigits.Partial.existsQuadraticJacobiCharacter
