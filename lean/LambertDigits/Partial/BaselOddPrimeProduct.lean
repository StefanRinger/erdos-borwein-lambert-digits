import LambertDigits.Partial.BaselPrimeProduct

/-! # Removal of the actual prime two from the Basel Euler product

The prime-two factor is replaced by one using a proved finite modification
of HasProd, and then the actual odd-prime subtype is recovered. This avoids
any appeal to formal cancellation of a possibly divergent infinite product.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the Basel factor
with only the actual prime-two factor removed. -/
def baselOddPrimeFactor (p : Nat.Primes) : ℝ :=
  if (p : ℕ) = 2 then 1 else baselPrimeFactor p

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the Basel
product after the actual factor at two is removed converges to 8/pi^2. -/
theorem baselOddPrimeExtendedHasProd :
    HasProd baselOddPrimeFactor (8 / Real.pi ^ 2) := by
  let pTwo : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hTwo : baselPrimeFactor pTwo = 3 / 4 := by norm_num [baselPrimeFactor, pTwo]
  have h := baselPrimeProductHasProd.congr_cofinite₀
    (s := {pTwo}) (g := baselOddPrimeFactor) (by
      intro p hp
      have hpTwo : p = pTwo := mem_singleton.mp hp
      rw [hpTwo, hTwo]
      norm_num) (by
      intro p hp
      have hpTwo : (p : ℕ) ≠ 2 := by
        intro heq
        exact hp (mem_singleton.mpr (Subtype.ext heq))
      simp only [baselOddPrimeFactor, if_neg hpTwo])
  have hvalue : (6 / Real.pi ^ 2) * (1 / (3 / 4)) = 8 / Real.pi ^ 2 := by ring
  simpa only [prod_singleton, baselOddPrimeFactor, show (pTwo : ℕ) = 2 from rfl,
    if_pos rfl, ite_true, hTwo, hvalue] using h

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the product on
the actual odd-prime subtype converges to 8/pi^2. -/
theorem baselOddPrimeProductHasProd :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} => baselPrimeFactor p.1)
      (8 / Real.pi ^ 2) := by
  apply (hasProd_subtype_iff_mulIndicator
    (f := baselPrimeFactor) (s := {p : Nat.Primes | (p : ℕ) ≠ 2})).mpr
  convert baselOddPrimeExtendedHasProd using 1
  funext p
  by_cases hp : (p : ℕ) = 2
  · simp [Set.mulIndicator, baselOddPrimeFactor, hp]
  · simp [Set.mulIndicator, baselOddPrimeFactor, hp]

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the actual odd
prime product is multipliable. -/
theorem baselOddPrimeProductMultipliable :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ≠ 2} => baselPrimeFactor p.1) :=
  baselOddPrimeProductHasProd.multipliable

/-- Paper: eq:gaussian-unit-mass (Equation (9.8)), the actual
convergent odd prime product has value exactly 8/pi^2. -/
theorem baselOddPrimeProduct :
    (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2}, baselPrimeFactor p.1) =
      8 / Real.pi ^ 2 := baselOddPrimeProductHasProd.tprod_eq

end LambertDigits.Partial
