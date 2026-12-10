import LambertDigits.Sieve.AtomHelpersNormalization
import LambertDigits.Arithmetic.Model.ModelAtomCharacterization

/-!
# Applying a sieve counting error to the actual prime atoms

The forbidden primes are exactly the zero rows of an admissible pattern.
The selected primes are incorporated into the CRT class. The last
statement normalizes an explicitly assumed counting error by the actual
size of the initial progression.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Arithmetic.Model.ModelOnePrime

/-- The natural core of the prescribed prime atom. -/
def patternsCoreNat (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) : ℕ :=
  ∏ t, patternsProduct T P v t

/-- Exactly the primes of the zero rows, now as a set of natural primes. -/
def patternsProhibitionPrime (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) : Finset ℕ :=
  (univ.filter (fun p : ↥P => v p = 0)).image Subtype.val

theorem patterns_core_nat_pos (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) : 0 < patternsCoreNat T P v :=
  prod_pos (fun t _ => patterns_product_pos T P v hP t)

theorem core_eq_patterns_core_nat (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hv : ∀ p, admissibleRow (v p)) :
    core (fun p : ↥P => (p.val : ℝ)) v = (patternsCoreNat T P v : ℝ) :=
  core_eq_patterns_product T P v hv

theorem patterns_prohibition_prime_subset (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) :
    patternsProhibitionPrime T P v ⊆ P := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := mem_image.mp hp
  exact q.property

@[simp] theorem val_mem_patterns_prohibition_prime (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (p : ↥P) :
    p.val ∈ patternsProhibitionPrime T P v ↔ v p = 0 := by
  constructor
  · intro hp
    obtain ⟨q, hq, heq⟩ := mem_image.mp hp
    have : q = p := Subtype.ext heq
    subst q
    exact (mem_filter.mp hq).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩

theorem zero_product_eq_prohibited_product (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) :
    zeroProduct (fun p : ↥P => (p.val : ℝ)) v =
      ∏ p ∈ patternsProhibitionPrime T P v, (1 - (T.card : ℝ) / (p : ℝ)) := by
  unfold zeroProduct patternsProhibitionPrime
  rw [prod_image]
  · simp only [Offset, Fintype.card_coe]
  · intro a _ b _ h
    exact Subtype.ext h

/-- The independent reference mass in the same natural CRT data. -/
theorem reference_mass_eq_v_div_patterns_core_nat (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    (referencePrimePatternsLaw T P hpos).mass v =
      zeroProduct (fun p : ↥P => (p.val : ℝ)) v / (patternsCoreNat T P v : ℝ) := by
  simpa only [zeroProduct, Offset, Fintype.card_coe, core_eq_patterns_core_nat T P v hv] using
    reference_prime_patterns_mass_eq_v_div_core T P hpos hdiam v hv

theorem zero_product_mem_icc (T P : Finset ℕ) (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (v : ↥P → Offset T → ℕ) :
    0 ≤ zeroProduct (fun p : ↥P => (p.val : ℝ)) v ∧
      zeroProduct (fun p : ↥P => (p.val : ℝ)) v ≤ 1 := by
  have hR : ∀ p : ↥P, (Fintype.card (Offset T) : ℝ) / (p.val : ℝ) ≤ 1 :=
    fun p => residue_classes_intensity_le_one (hpos p)
      (fun t : Offset T => site p.val (hpos p) t.val)
      (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))
  constructor
  · exact zero_product_nonneg _ hR v
  · unfold zeroProduct
    calc
      _ ≤ ∏ _p ∈ univ.filter (fun p : ↥P => v p = 0), (1 : ℝ) :=
        prod_le_prod₀ (fun p _ => sub_nonneg.mpr (hR p))
          (fun p _ => sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = 1 := by simp

/-- The zero row exclusions transfer without loss to the natural prime set. -/
theorem zero_rows_prohibition_iff (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) (n : ℕ) :
    (∀ p : ↥P, v p = 0 → ∀ t : Offset T, ¬p.val ∣ n + t.val) ↔
      ∀ p ∈ patternsProhibitionPrime T P v, ∀ t ∈ T, ¬p ∣ n + t := by
  constructor
  · intro h p hp t ht
    have hpP : p ∈ P := patterns_prohibition_prime_subset T P v hp
    exact h ⟨p, hpP⟩ ((val_mem_patterns_prohibition_prime T P v ⟨p, hpP⟩).mp hp) ⟨t, ht⟩
  · intro h p hp t
    exact h p.val ((val_mem_patterns_prohibition_prime T P v p).mpr hp) t.val t.property

theorem patterns_prohibition_prime_coprime_total_modulus (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : ℕ) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (p : ℕ) (hp : p ∈ patternsProhibitionPrime T P v) :
    p.Coprime (Q * patternsCoreNat T P v) := by
  have hpP : p ∈ P := patterns_prohibition_prime_subset T P v hp
  exact zero_row_coprime_total_modulus T P v hP Q hPQ ⟨p, hpP⟩
    ((val_mem_patterns_prohibition_prime T P v ⟨p, hpP⟩).mp hp)

/-- The actual atom fiber is exactly the sieved segment of the prescribed
CRT progression. The real interval endpoints remain the same. -/
theorem patterns_fiber_eq_sieve_sample (N : ℝ) (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hv : ∀ p, admissibleRow (v p))
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) :
    ((probe N Q s).filter fun n => primePatterns T P n = v) =
      ((probe N (Q * patternsCoreNat T P v) (patternsClass T P v hP hv Q hQ hPQ s)).filter
        fun n => ∀ p ∈ patternsProhibitionPrime T P v, ∀ t ∈ T, ¬p ∣ n + t) := by
  ext n
  simp only [patternsCoreNat, probe, initialClass, mem_filter, Nat.ModEq,
    Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt (patternsClass T P v hP hv Q hQ hPQ s).isLt]
  simp only [and_assoc]
  apply and_congr_right
  intro _
  rw [atom_iff_crt_and_zero_rows T P v hP hv hdiam Q hQ hPQ s n]
  exact and_congr_right (fun _ => zero_rows_prohibition_iff T P v n)

/-- The normalized pointwise small-atom error from the sieve comparison
with its real length main term. The core cutoff is needed only for summation. -/
theorem prime_atom_deviation_le_of_sieve (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hxi : 0 ≤ xi)
    (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (hH : 6 ≤ N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1))
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p))
    (hSieb :
      |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) -
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v| ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) *
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v +
        N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1)) :
    |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
      (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).pos)).mass v| ≤
    (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) *
      (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).pos)).mass v +
      3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  let hpos : ∀ p : ↥P, 0 < p.val := fun p => (hP p.val p.property).pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := by linarith
  have hd : (1 : ℝ) ≤ (patternsCoreNat T P v : ℝ) := by
    have hdNat : 1 ≤ patternsCoreNat T P v := patterns_core_nat_pos T P v hP
    exact_mod_cast hdNat
  have hδ : (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) ≤ 1 / 2 := by
    have hh : Real.exp (-(xi ^ 3)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hxi 3))
    linarith
  have hV := zero_product_mem_icc T P hpos hdiam v
  have h := sieve_error_normalization N Q (patternsCoreNat T P v)
    (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) (probe N Q s).card
    (((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ)
    (zeroProduct (fun p : ↥P => (p.val : ℝ)) v)
    ((1 / 2 : ℝ) * Real.exp (-(xi ^ 3)))
    (N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1))
    hQr hN hd hV.1 hV.2 (by positivity) hδ hH (by simp)
    (sample_card_error_sharp N Q s hN0.le hQ).le hSieb
  rw [sieve_error_normalization_power N Q (Real.log N) T.card hN0] at h
  simp only [arithmetic_prime_patterns_mass,
    reference_mass_eq_v_div_patterns_core_nat T P hpos hdiam v hv]
  exact h

#print axioms patterns_fiber_eq_sieve_sample
#print axioms patterns_prohibition_prime_coprime_total_modulus
#print axioms prime_atom_deviation_le_of_sieve

end LambertDigits.Sieve
