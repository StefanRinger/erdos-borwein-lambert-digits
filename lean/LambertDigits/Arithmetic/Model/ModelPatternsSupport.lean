import LambertDigits.Arithmetic.Model.ModelReferenceAtomMass

/-!
# The complete finite support of the prime atoms

Short shift sets allow only the zero
row or a unit vector for each prime. Both actual laws are concentrated
on the finite image of all option coordinates. The small-atom
discrepancy is therefore exactly a finite sum over this support and
the original core cutoff; no mass is lost.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelLargeAtoms

open ModelOnePrime

variable {I J : Type} [Fintype I] [Fintype J]

/-- Option none encodes the zero row, and some i the unit vector i. -/
def rowsCode : Option I → (I → ℕ)
  | none => 0
  | some i => unit i

def patternsCode (c : J → Option I) : J → I → ℕ := fun j => rowsCode (c j)

/-- An actually finite pattern universe, not merely a countable
superset with atoms discarded afterwards. -/
def patternsSupport : Finset (J → I → ℕ) :=
  univ.image (patternsCode (I := I) (J := J))

omit [Fintype I] in
theorem rows_code_admissible (c : Option I) : admissibleRow (rowsCode c) := by
  cases c with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨i, rfl⟩

theorem mem_patterns_support_iff (v : J → I → ℕ) :
    v ∈ patternsSupport ↔ ∀ j, admissibleRow (v j) := by
  constructor
  · intro hv
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    intro j
    exact rows_code_admissible (c j)
  · intro hv
    have hc : ∀ j, ∃ c : Option I, rowsCode c = v j := by
      intro j
      rcases hv j with hz | ⟨i, hi⟩
      · exact ⟨none, hz.symm⟩
      · exact ⟨some i, hi.symm⟩
    choose c hc using hc
    apply mem_image.mpr
    exact ⟨c, mem_univ c, funext hc⟩

omit [Fintype I] in
theorem rows_code_injective : Function.Injective (rowsCode (I := I)) := by
  intro a b hab
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some j => exact False.elim (unit_ne_zero j hab.symm)
  | some i =>
      cases b with
      | none => exact False.elim (unit_ne_zero i hab)
      | some j => exact congrArg some (unit_inj.mp hab)

omit [Fintype I] [Fintype J] in
theorem patterns_code_injective : Function.Injective (patternsCode (I := I) (J := J)) := by
  intro a b hab
  funext j
  exact rows_code_injective (congrFun hab j)

theorem patterns_support_card :
    (patternsSupport (I := I) (J := J)).card =
      (Fintype.card I + 1) ^ Fintype.card J := by
  rw [patternsSupport, card_image_of_injective _ patterns_code_injective, card_univ]
  simp only [Fintype.card_fun, Fintype.card_option]

end LambertDigits.Arithmetic.Model.ModelLargeAtoms

namespace LambertDigits.Arithmetic.Model.ModelImport

open ModelOnePrime ModelLargeAtoms DiscreteDistribution

/-- The actual prime indicator rows are admissible; exclusivity concerns
only distinct shifts, not squarefreeness of n+t. -/
theorem prime_patterns_admissible_row (T P : Finset ℕ) (n : ℕ)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (p : ↥P) : admissibleRow (primePatterns T P n p) := by
  by_cases ht : ∃ t : Offset T, p.val ∣ n + t.val
  · obtain ⟨t, ht⟩ := ht
    right
    refine ⟨t, ?_⟩
    funext u
    by_cases hu : u = t
    · subst u
      simp [primePatterns, unit, ht]
    · have hnu : ¬p.val ∣ n + u.val := by
        intro hdu
        apply hu
        apply Subtype.ext
        exact divisor_exclusive (hdiam p.val p.property u.val u.property t.val t.property)
          hdu ht
      simp [primePatterns, unit, hu, hnu]
  · left
    funext t
    have hnt : ¬p.val ∣ n + t.val := fun h => ht ⟨t, h⟩
    simp [primePatterns, hnt]

theorem prime_patterns_mem_support (T P : Finset ℕ) (n : ℕ)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    primePatterns T P n ∈ patternsSupport :=
  (mem_patterns_support_iff _).mpr (prime_patterns_admissible_row T P n hdiam)

theorem arithmetic_prime_patterns_mass_zero_outside (N : ℝ) (Q : ℕ)
    (T P : Finset ℕ) (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : v ∉ patternsSupport) :
    (arithmeticPrimePatternsLaw N Q T P s hS).mass v = 0 := by
  exact image_mass_zero_outside _ (primePatterns T P) patternsSupport
    (fun n => prime_patterns_mem_support T P n hdiam) hv

theorem arithmetic_prime_patterns_mass_eq_zero_of_invalid_row
    (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : ∃ p, ¬admissibleRow (v p)) :
    (arithmeticPrimePatternsLaw N Q T P s hS).mass v = 0 := by
  apply arithmetic_prime_patterns_mass_zero_outside N Q T P s hS hdiam v
  intro hm
  obtain ⟨p, hp⟩ := hv
  exact hp ((mem_patterns_support_iff v).mp hm p)

theorem reference_prime_patterns_mass_zero_outside (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : v ∉ patternsSupport) :
    (referencePrimePatternsLaw T P hpos).mass v = 0 := by
  apply reference_prime_patterns_mass_eq_zero_of_invalid_row T P hpos hdiam v
  exact not_forall.mp (fun h => hv ((mem_patterns_support_iff v).mpr h))

/-- Both laws retain their full mass one on the finite support. -/
theorem prime_patterns_support_normalized (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    (∑ v ∈ patternsSupport, (arithmeticPrimePatternsLaw N Q T P s hS).mass v) = 1 ∧
      (∑ v ∈ patternsSupport, (referencePrimePatternsLaw T P hpos).mass v) = 1 := by
  constructor
  · calc
      _ = ∑' v, (arithmeticPrimePatternsLaw N Q T P s hS).mass v :=
        (tsum_eq_sum (fun v hv =>
          arithmetic_prime_patterns_mass_zero_outside N Q T P s hS hdiam v hv)).symm
      _ = 1 := (arithmeticPrimePatternsLaw N Q T P s hS).sum.tsum_eq
  · calc
      _ = ∑' v, (referencePrimePatternsLaw T P hpos).mass v :=
        (tsum_eq_sum (fun v hv =>
          reference_prime_patterns_mass_zero_outside T P hpos hdiam v hv)).symm
      _ = 1 := (referencePrimePatternsLaw T P hpos).sum.tsum_eq



theorem small_atom_deviation_eq_finite_sum (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    smallAtomDeviation N Q T P s hS hpos =
      ∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)).filter
        (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ)),
        |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
          (referencePrimePatternsLaw T P hpos).mass v| := by
  unfold smallAtomDeviation partialDeviation
  rw [sum_filter]
  apply tsum_eq_sum
  intro v hv
  rw [arithmetic_prime_patterns_mass_zero_outside N Q T P s hS hdiam v hv,
    reference_prime_patterns_mass_zero_outside T P hpos hdiam v hv]
  simp

#print axioms prime_patterns_admissible_row
#print axioms arithmetic_prime_patterns_mass_eq_zero_of_invalid_row
#print axioms prime_patterns_support_normalized
#print axioms small_atom_deviation_eq_finite_sum

end LambertDigits.Arithmetic.Model.ModelImport
