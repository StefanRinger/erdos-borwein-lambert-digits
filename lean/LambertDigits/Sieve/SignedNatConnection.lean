import LambertDigits.Sieve.SmallAtomsProof
import LambertDigits.Sieve.TwoShifts

/-! # The signed pair as a pair of natural arguments

At sufficiently large uniform scales, every actual source `n` and allowed
signed shift `b` satisfy the strict positivity `0 < (n: ℤ) + b`.
The second integer window count therefore agrees exactly with the
natural count at `Int.toNat ((n: ℤ) + b)`. The coupling, both marginal
laws and their error bound remain the same.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution

set_option backward.isDefEq.respectTransparency false

/-- The upper endpoint of the prime window lies below the source scale. -/
theorem model_window_upper_le_scale {N xi : ℝ} (hN : 1 ≤ N) (hxi : 2 ≤ xi) :
    N ^ ((xi ^ 4)⁻¹) ≤ N := by
  have hpow : 1 ≤ xi ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ xi)
  calc
    _ ≤ N ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (inv_le_one_of_one_le₀ hpow)
    _ = N := Real.rpow_one N

/-- An actual source lies strictly above the real lower endpoint,
including at noninteger scales. -/
theorem sample_source_gt_scale {N : ℝ} {Q n : ℕ} {s : Fin Q}
    (hn : n ∈ probe N Q s) : N < (n : ℝ) := by
  exact Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1

/-- Uniform positivity for both signs of the shift. -/
theorem signed_shift_pos_uniform :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ xi : ℝ,
      2 ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ b : ℤ, |(b : ℝ)| < xi ^ 12 →
          ∀ n : ℕ, N < (n : ℝ) → 0 < (n : ℤ) + b := by
  obtain ⟨N₀, hN₀, hWindowRange⟩ := model_sieve_window_uniform
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN xi hxi hupper b hb n hn
  have hN1 : 1 ≤ N := by linarith
  have hxiN : xi ^ 12 < N :=
    (hWindowRange N hN xi hxi hupper).trans_le (model_window_upper_le_scale hN1 hxi)
  have hbN : |(b : ℝ)| < N := hb.trans hxiN
  have hbneg := (abs_lt.mp hbN).1
  have hpos : (0 : ℝ) < (n : ℝ) + (b : ℝ) := by linarith
  exact_mod_cast hpos

/-- After a nonnegative embedding, divisibility transfers unchanged to ℕ.
The statement does not require primality. -/
theorem int_divisible_iff_to_nat_divisible (p n : ℕ) (b : ℤ)
    (hpos : 0 ≤ (n : ℤ) + b) :
    (p : ℤ) ∣ (n : ℤ) + b ↔ p ∣ Int.toNat ((n : ℤ) + b) := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos]

/-- The ordered pair of natural window prime divisor counts. -/
def natPairCount (P : Finset ℕ) (b : ℤ) (n : ℕ) : ℕ × ℕ :=
  ((P.filter fun p : ℕ => p ∣ n).card,
    (P.filter fun p : ℕ => p ∣ Int.toNat ((n : ℤ) + b)).card)

/-- Equality of the entire pairs of counts, without a probability statement. -/
theorem pair_count_eq_nat_pair_count (P : Finset ℕ) (b : ℤ) (n : ℕ)
    (hpos : 0 ≤ (n : ℤ) + b) :
    pairCount P b n = natPairCount P b n := by
  apply Prod.ext
  · rfl
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _hp
    exact int_divisible_iff_to_nat_divisible p n b hpos

/-- The existing coupling assigns mass zero outside its actual source. -/
theorem TwoShiftsPairCoupling.mass_zero_outside_sample
    {N xi : ℝ} {Q : ℕ} {P : Finset ℕ} {b : ℤ} {s : Fin Q}
    (C : TwoShiftsPairCoupling N xi Q P b s)
    (n : ℕ) (z : ℕ × ℕ) (hn : n ∉ probe N Q s) : C.law.mass (n, z) = 0 := by
  have hle := (C.law.sum.summable.prod_factor n).le_tsum z
    (fun z' _ => C.law.nonneg (n, z'))
  rw [C.arith_marginal n, if_neg hn] at hle
  exact le_antisymm hle (C.law.nonneg (n, z))

/-- The two formulations of the error mass agree exactly on the same
coupling. No recoupling is performed and no error is added. -/
theorem TwoShiftsPairCoupling.error_mass_nat_eq
    {N xi : ℝ} {Q : ℕ} {P : Finset ℕ} {b : ℤ} {s : Fin Q}
    (C : TwoShiftsPairCoupling N xi Q P b s)
    (hpos : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + b) :
    C.law.eventMass (fun nz => natPairCount P b nz.1 ≠ nz.2) =
      C.law.eventMass (fun nz => pairCount P b nz.1 ≠ nz.2) := by
  unfold eventMass
  apply tsum_congr
  intro nz
  dsimp only
  by_cases hn : nz.1 ∈ probe N Q s
  · have he := pair_count_eq_nat_pair_count P b nz.1 (hpos nz.1 hn)
    by_cases hbad : natPairCount P b nz.1 ≠ nz.2 <;> simp [he, hbad]
  · have hz := C.mass_zero_outside_sample nz.1 nz.2 hn
    simp only [hz, ite_self]

/-- The unchanged global error bound for the natural arguments. -/
theorem TwoShiftsPairCoupling.error_nat_of_positive
    {N xi : ℝ} {Q : ℕ} {P : Finset ℕ} {b : ℤ} {s : Fin Q}
    (C : TwoShiftsPairCoupling N xi Q P b s)
    (hpos : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + b) :
    C.law.eventMass (fun nz => natPairCount P b nz.1 ≠ nz.2) ≤ 4 / xi ^ 4 := by
  rw [C.error_mass_nat_eq hpos]
  exact C.error

/-- The same coupling with an explicitly positive second argument and the
additionally named natural window count. Both marginal laws are inherited. -/
structure TwoShiftsNatPairCoupling (N xi : ℝ) (Q : ℕ)
    (P : Finset ℕ) (b : ℤ) (s : Fin Q)
    extends TwoShiftsPairCoupling N xi Q P b s where
  sourcePos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + b
  errorNat : law.eventMass (fun nz => natPairCount P b nz.1 ≠ nz.2) ≤ 4 / xi ^ 4

/-- The natural arguments have the same uniform parameters and error bound
as the signed pair version. -/
def twoShiftsNatPairModelUniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ P : Finset ℕ,
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| < xi ^ 12 →
            ∀ s : Fin Q, Nonempty (TwoShiftsNatPairCoupling N xi Q P b s)

/-- The transfer increases only a uniform lower bound on the scale. -/
theorem two_shifts_nat_pair_model_of_pair (hM : twoShiftsPairModelUniform) :
    twoShiftsNatPairModelUniform := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hC⟩ := hM
  obtain ⟨N₁, _hN₁, hpositiv⟩ := signed_shift_pos_uniform
  refine ⟨max N₀ N₁, xi₀, hN₀.trans (le_max_left _ _), hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s
  obtain ⟨C⟩ := hC N xi ((le_max_left _ _).trans hN) hxi hupper Q hQ hQN
    P hP b hb hbabs s
  have hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + b := by
    intro n hn
    exact hpositiv N ((le_max_right _ _).trans hN) xi (hxi₀.trans hxi)
      hupper b hbabs n (sample_source_gt_scale hn)
  exact ⟨{
    toTwoShiftsPairCoupling := C
    sourcePos := hpos
    errorNat := C.error_nat_of_positive (fun n hn => (hpos n hn).le) }⟩

/-- The unconditional natural transfer of the established model coupling. -/
theorem two_shifts_nat_pair_model : twoShiftsNatPairModelUniform :=
  two_shifts_nat_pair_model_of_pair
    (two_shifts_pair_model_of_uniform
      (model_lemma26_uniform_of_small_atoms small_atoms_uniform))

#print axioms signed_shift_pos_uniform
#print axioms int_divisible_iff_to_nat_divisible
#print axioms pair_count_eq_nat_pair_count
#print axioms TwoShiftsPairCoupling.error_mass_nat_eq
#print axioms two_shifts_nat_pair_model_of_pair
#print axioms two_shifts_nat_pair_model

end LambertDigits.Sieve
