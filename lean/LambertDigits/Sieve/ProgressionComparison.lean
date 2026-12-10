import LambertDigits.Arithmetic.Model.ModelAtomCRT
import LambertDigits.Arithmetic.Model.ModelProgressionNormalization
import LambertDigits.Arithmetic.Model.ModelBandExpansion

/-!
# Simultaneous prime hits in an arbitrary initial class

The subsets in the Bonferroni sieve are counted by actual disjoint
CRT classes. The main term uses the real length N/Q; each individual
CRT class therefore has the established error less than one. This
finite counting theorem imposes neither a restriction on the initial
class nor an upper bound on the modulus.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelBandExpansion

/-- A prime hits at least one of the prescribed shifts. -/
def primeHits (T : Finset ℕ) (n p : ℕ) : Prop := ∃ t ∈ T, p ∣ n + t

/-- All selected primes hit a shift. -/
def hitsSample (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q) : Finset ℕ :=
  (probe N Q s).filter (fun n => ∀ p ∈ P, primeHits T n p)

def primeModulus (P : Finset ℕ) : ℕ := ∏ p : ↥P, p.val

theorem prime_modulus_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < primeModulus P := prod_pos (fun p _ => (hP p.val p.property).pos)

theorem prime_family_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun p q : ↥P => p.val.Coprime q.val) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
    (fun h => hpq (Subtype.ext h))

/-- Each assignment of the selected primes to shifts corresponds to
exactly one class, including the initial modulus Q. -/
def assignmentClass (Q : ℕ) (hQ : 0 < Q) (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (s : Fin Q) (a : ↥P → Offset T) : Fin (Q * primeModulus P) :=
  totalClass Q hQ (fun p : ↥P => p.val)
    (fun p => (hP p.val p.property).pos) (prime_family_coprime P hP)
    (fun p => (hPQ p.val p.property).symm) s
    (fun p => site p.val (hP p.val p.property).pos (a p).val)

/-- The concrete class sample is exactly the prescribed hit event. -/
theorem mem_assignment_sample (N : ℝ) (Q : ℕ) (hQ : 0 < Q) (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (s : Fin Q) (a : ↥P → Offset T) (n : ℕ) :
    n ∈ probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a) ↔
      n ∈ probe N Q s ∧ ∀ p : ↥P, p.val ∣ n + (a p).val := by
  have hc := total_class_mod_exactly Q hQ (fun p : ↥P => p.val)
    (fun p => (hP p.val p.property).pos) (prime_family_coprime P hP)
    (fun p => (hPQ p.val p.property).symm) s
    (fun p => site p.val (hP p.val p.property).pos (a p).val) n
  change (n % Q = s.val ∧
    ∀ p : ↥P, n % p.val = (site p.val (hP p.val p.property).pos (a p).val).val) ↔
    n % (Q * primeModulus P) = (assignmentClass Q hQ T P hP hPQ s a).val at hc
  simp_rw [← divisible_iff_site] at hc
  simp only [probe, initialClass, mem_filter, Nat.ModEq,
    Nat.mod_eq_of_lt s.isLt,
    Nat.mod_eq_of_lt (assignmentClass Q hQ T P hP hPQ s a).isLt]
  rw [← hc]
  tauto

/-- All hit events decompose into the assignment progressions. -/
theorem hits_sample_eq_bi_union (N : ℝ) (Q : ℕ) (hQ : 0 < Q) (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) :
    hitsSample N Q T P s =
      univ.biUnion (fun a : ↥P → Offset T =>
        probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a)) := by
  ext n
  simp only [hitsSample, mem_filter, mem_biUnion, mem_univ, true_and,
    mem_assignment_sample]
  constructor
  · rintro ⟨hn, hall⟩
    have hh : ∀ p : ↥P, ∃ t : Offset T, p.val ∣ n + t.val := by
      intro p
      obtain ⟨t, ht, hd⟩ := hall p.val p.property
      exact ⟨⟨t, ht⟩, hd⟩
    choose a ha using hh
    exact ⟨a, hn, ha⟩
  · rintro ⟨a, hn, ha⟩
    refine ⟨hn, ?_⟩
    intro p hp
    exact ⟨(a ⟨p, hp⟩).val, (a ⟨p, hp⟩).property, ha ⟨p, hp⟩⟩

/-- The diameter bound makes the union above disjoint. -/
theorem assignment_samples_disjoint (N : ℝ) (Q : ℕ) (hQ : 0 < Q)
    (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPQ : ∀ p ∈ P, p.Coprime Q)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (s : Fin Q) :
    Pairwise (fun a b : ↥P → Offset T =>
      Disjoint (probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a))
        (probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s b))) := by
  intro a b hab
  apply disjoint_left.mpr
  intro n hna hnb
  have ha := (mem_assignment_sample N Q hQ T P hP hPQ s a n).mp hna
  have hb := (mem_assignment_sample N Q hQ T P hP hPQ s b n).mp hnb
  apply hab
  funext p
  apply Subtype.ext
  exact divisor_exclusive
    (hdiam p.val p.property (a p).val (a p).property (b p).val (b p).property)
    (ha.2 p) (hb.2 p)

/-- The exact count sum over R^|P| genuinely distinct hit classes. -/
theorem hits_sample_card_eq_sum (N : ℝ) (Q : ℕ) (hQ : 0 < Q)
    (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPQ : ∀ p ∈ P, p.Coprime Q)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (s : Fin Q) :
    (hitsSample N Q T P s).card =
      ∑ a : ↥P → Offset T,
        (probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a)).card := by
  rw [hits_sample_eq_bi_union N Q hQ T P hP hPQ s]
  apply card_biUnion
  intro a _ b _ hab
  exact assignment_samples_disjoint N Q hQ T P hP hPQ hdiam s hab

/-- The exact dimension dependent main term identity. -/
theorem prime_modulus_main_term (N : ℝ) (Q : ℕ) (T P : Finset ℕ) :
    (T.card : ℝ) ^ P.card * (N / ((Q : ℝ) * primeModulus P)) =
      (N / Q) * ∏ p ∈ P, ((T.card : ℝ) / p) := by
  have hp : (primeModulus P : ℝ) = ∏ p ∈ P, (p : ℝ) := by
    unfold primeModulus
    rw [Nat.cast_prod]
    exact Finset.prod_coe_sort P (fun p : ℕ => (p : ℝ))
  rw [hp, prod_div_distrib, prod_const]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Bonferroni subset counting with the sharp factor R^|P|.
The sample may be empty; N/Q is the real progression length. -/
theorem hits_sample_card_error (N : ℝ) (hN : 0 ≤ N) (Q : ℕ) (hQ : 0 < Q)
    (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPQ : ∀ p ∈ P, p.Coprime Q)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (s : Fin Q) :
    |((hitsSample N Q T P s).card : ℝ) -
      (N / Q) * ∏ p ∈ P, ((T.card : ℝ) / p)| ≤ (T.card : ℝ) ^ P.card := by
  have hprod : 0 < Q * primeModulus P := Nat.mul_pos hQ (prime_modulus_pos P hP)
  have hc := hits_sample_card_eq_sum N Q hQ T P hP hPQ hdiam s
  have hsum : ((hitsSample N Q T P s).card : ℝ) =
      ∑ a : ↥P → Offset T,
        ((probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a)).card : ℝ) :=
    by exact_mod_cast hc
  rw [hsum, ← prime_modulus_main_term]
  have hconst : (∑ _a : ↥P → Offset T, N / ((Q : ℝ) * primeModulus P)) =
      (T.card : ℝ) ^ P.card * (N / ((Q : ℝ) * primeModulus P)) := by
    simp [Fintype.card_fun]
  rw [← hconst, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a : ↥P → Offset T,
        |((probe N (Q * primeModulus P) (assignmentClass Q hQ T P hP hPQ s a)).card : ℝ) -
          N / ((Q : ℝ) * primeModulus P)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ↥P → Offset T, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      simpa only [Nat.cast_mul] using
        (sample_card_error_sharp N (Q * primeModulus P)
          (assignmentClass Q hQ T P hP hPQ s a) hN hprod).le
    _ = _ := by simp [Fintype.card_fun]

/-- The form using subset indicators for the generic sieve theorem. -/
theorem all_hits_sum_error (N : ℝ) (hN : 0 ≤ N) (Q : ℕ) (hQ : 0 < Q)
    (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hPQ : ∀ p ∈ P, p.Coprime Q)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (s : Fin Q) :
    |(∑ n ∈ probe N Q s, allHits P (primeHits T n)) -
      (N / Q) * ∏ p ∈ P, ((T.card : ℝ) / p)| ≤ (T.card : ℝ) ^ P.card := by
  have hcard : (∑ n ∈ probe N Q s, allHits P (primeHits T n)) =
      ((hitsSample N Q T P s).card : ℝ) := by
    simp only [hitsSample, natCast_card_filter, allHits]
  rw [hcard]
  exact hits_sample_card_error N hN Q hQ T P hP hPQ hdiam s

#print axioms hits_sample_card_error
#print axioms all_hits_sum_error

end LambertDigits.Sieve
