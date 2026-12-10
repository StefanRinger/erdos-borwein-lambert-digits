import LambertDigits.Sieve.SmallAtomsProof
import LambertDigits.Sieve.PrimeClasses
import LambertDigits.Sieve.TwoShifts
import LambertDigits.Sieve.SieveLemmaA6
import LambertDigits.Sieve.SignedNatConnection
import LambertDigits.Sieve.PairEvents

/-! The small-atom bound and its uniform contract are established in the
small-atom proof module. Here the unchanged agreed interfaces and the
integer, multiple-class and ordered pair versions are exported without
further input. The general progression version of relative sieve the corresponding statement
is also included. The pair of natural arguments and the uniform event
bound are additionally available for direct use.
-/

noncomputable section

namespace LambertDigits.Sieve

/-- The agreed uniform single-color interface, without an assumption. -/
theorem model_lemma26_uniform : LambertDigits.Arithmetic.Model.modelLemma26Uniform :=
  model_lemma26_uniform_of_small_atoms small_atoms_uniform

/-- Exactly the model contract used by the existing main theorems. -/
theorem model_lemma26 : LambertDigits.Arithmetic.Model.modelLemma26 :=
  LambertDigits.Arithmetic.Model.model_lemma26_of_uniform model_lemma26_uniform

/-- Integer shifts with the actual source in the original residue class;
the signs and absolute positions of the shifts cause no error. -/
theorem model_lemma26_integer :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ (T : Finset ℤ) (P : Finset ℕ), (T.card : ℝ) ≤ xi ^ 3 →
            (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ s : Fin Q, Nonempty (IntegerModelCoupling N xi Q T P s) :=
  integer_model_lemma26_of_uniform model_lemma26_uniform

/-- Arbitrary finite prime classes and natural shifts. The common thresholds
are chosen before the color type and the partition into classes. -/
theorem model_lemma26_colored : PrimeClasses.colorModelLemma26Uniform :=
  PrimeClasses.color_model_lemma26_uniform_of_small_atoms small_atoms_uniform

/-- The full paper statement: integer shifts, arbitrarily many finite prime
classes, the original uniform n and a global error 4/xi⁴. -/
theorem model_lemma26_integer_colored : PrimeClasses.integerColorModelLemma26Uniform :=
  PrimeClasses.integer_color_model_lemma26_uniform_of_small_atoms small_atoms_uniform

/-- Direct interface for 4D: the ordered pair of window prime counts of n
and n+b, both signs of b, and two independent Poisson variables of equal mean. -/
theorem model_lemma26_two_shifts : twoShiftsPairModelUniform :=
  two_shifts_pair_model_of_uniform model_lemma26_uniform

/-- Lemma for arbitrary arithmetic progressions and integer shifts,
with the exact relative and additive errors from the paper.
-/
theorem relative_sieve_lemma_a6 : sieveLemmaA6 :=
  sieve_lemma_a6

/-- The signed pair with an explicitly positive second natural source;
the same coupling and the same global error. -/
theorem model_lemma26_two_shifts_nat : twoShiftsNatPairModelUniform :=
  two_shifts_nat_pair_model

/-- A direct frequency bound for every event of the ordered pair under
the original residue class sample. -/
theorem model_lemma26_two_shifts_events : twoShiftsPairEventUniform :=
  pair_event_comparison_uniform

#print axioms small_atom_deviation_le_paper
#print axioms small_atoms_uniform
#print axioms model_lemma26_uniform
#print axioms model_lemma26
#print axioms model_lemma26_integer
#print axioms model_lemma26_colored
#print axioms model_lemma26_integer_colored
#print axioms model_lemma26_two_shifts
#print axioms relative_sieve_lemma_a6
#print axioms model_lemma26_two_shifts_nat
#print axioms model_lemma26_two_shifts_events

end LambertDigits.Sieve
