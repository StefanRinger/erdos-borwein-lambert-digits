import LambertDigits.Arithmetic.Model.ModelPatternsSupport
import LambertDigits.Arithmetic.Model.ModelAtomCRT

/-!
# The exact event of an arbitrary admissible prime atom

Atom coordinates are formed from an
arbitrary admissible pattern of prime rows, rather than only from
an already realized n. The atom event is exactly the CRT progression
of its prescribed divisors together with the zero row exclusions.
This module contains no estimate for the number of sieved points.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

open ModelOnePrime ModelLargeAtoms

/-- The prime indices assigned to a shift by the prescribed pattern. -/
def patternsPrimeFiber (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) (t : Offset T) :
    Finset ↥P := univ.filter (fun p => v p t = 1)

/-- The natural atom coordinate of an arbitrary admissible pattern. -/
def patternsProduct (T P : Finset ℕ) (v : ↥P → Offset T → ℕ) (t : Offset T) : ℕ :=
  ∏ p ∈ patternsPrimeFiber T P v t, p.val

@[simp] theorem mem_patterns_prime_fiber (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (t : Offset T) (p : ↥P) :
    p ∈ patternsPrimeFiber T P v t ↔ v p t = 1 := by
  simp [patternsPrimeFiber]

theorem admissible_row_one_exclusive {I : Type} (v : I → ℕ)
    (hv : admissibleRow v) {t u : I} (ht : v t = 1) (hu : v u = 1) : t = u := by
  rcases hv with rfl | ⟨i, rfl⟩
  · simp at ht
  · have ht' : t = i := by simpa [unit] using ht
    have hu' : u = i := by simpa [unit] using hu
    exact ht'.trans hu'.symm

theorem patterns_prime_fiber_disjoint (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hv : ∀ p, admissibleRow (v p)) {t u : Offset T} (htu : t ≠ u) :
    Disjoint (patternsPrimeFiber T P v t) (patternsPrimeFiber T P v u) := by
  apply disjoint_left.mpr
  intro p hpt hpu
  exact htu (admissible_row_one_exclusive (v p) (hv p)
    ((mem_patterns_prime_fiber T P v t p).mp hpt)
    ((mem_patterns_prime_fiber T P v u p).mp hpu))

theorem patterns_product_pos (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : Offset T) : 0 < patternsProduct T P v t :=
  prod_pos (fun p _ => (hP p.val p.property).pos)

theorem patterns_product_squarefree (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : Offset T) : Squarefree (patternsProduct T P v t) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    apply Nat.coprime_iff_isRelPrime.mp
    apply (Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
    exact fun h => hpq (Subtype.ext h)
  · intro p _
    exact (hP p.val p.property).squarefree

theorem patterns_product_coprime_modulus (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (Q : ℕ) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (t : Offset T) : (patternsProduct T P v t).Coprime Q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p _
  exact hPQ p.val p.property

theorem patterns_product_pairwise (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hv : ∀ p, admissibleRow (v p)) :
    Pairwise (fun t u => (patternsProduct T P v t).Coprime (patternsProduct T P v u)) := by
  intro t u htu
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply (Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
  intro hpq
  have heq : p = q := Subtype.ext hpq
  subst q
  exact disjoint_left.mp (patterns_prime_fiber_disjoint T P v hv htu) hp hq

theorem prime_dvd_patterns_product (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (t : Offset T) (p : ↥P) (hp : v p t = 1) : p.val ∣ patternsProduct T P v t :=
  Finset.dvd_prod_of_mem _ ((mem_patterns_prime_fiber T P v t p).mpr hp)

theorem patterns_product_dvd_iff (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : Offset T) (a : ℕ) :
    patternsProduct T P v t ∣ a ↔ ∀ p : ↥P, v p t = 1 → p.val ∣ a := by
  constructor
  · intro hd p hp
    exact (prime_dvd_patterns_product T P v t p hp).trans hd
  · intro hd
    apply Finset.prod_dvd_of_isRelPrime
    · intro p _ q _ hpq
      apply Nat.coprime_iff_isRelPrime.mp
      apply (Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
      exact fun h => hpq (Subtype.ext h)
    · intro p hp
      exact hd p ((mem_patterns_prime_fiber T P v t p).mp hp)

theorem admissible_row_prod {I : Type} [Fintype I] (v : I → ℕ)
    (hv : admissibleRow v) (a : ℕ) :
    (∏ t, if v t = 1 then a else 1) = if v = 0 then 1 else a := by
  rcases hv with rfl | ⟨i, rfl⟩
  · simp
  · simp [unit, unit_ne_zero]

theorem patterns_product_assembly_eq (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hv : ∀ p, admissibleRow (v p)) :
    (∏ t, patternsProduct T P v t) = ∏ p : ↥P, if v p = 0 then 1 else p.val := by
  unfold patternsProduct patternsPrimeFiber
  simp_rw [prod_filter]
  rw [prod_comm]
  exact prod_congr rfl (fun p _ => admissible_row_prod (v p) (hv p) p.val)

/-- The same natural core occurs before and after passing to coordinates. -/
theorem core_eq_patterns_product (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hv : ∀ p, admissibleRow (v p)) :
    core (fun p : ↥P => (p.val : ℝ)) v = ((∏ t, patternsProduct T P v t : ℕ) : ℝ) := by
  rw [patterns_product_assembly_eq T P v hv, Nat.cast_prod]
  apply prod_congr rfl
  intro p _
  by_cases hp : v p = 0 <;> simp [coreFactor, hp]

/-- A zero row prime occurs in none of the prescribed coordinates. -/
theorem zero_row_coprime_patterns_product (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (p : ↥P) (hp : v p = 0) (t : Offset T) :
    p.val.Coprime (patternsProduct T P v t) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply (Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
  intro he
  have hpq : p = q := Subtype.ext he
  subst q
  have hh := (mem_patterns_prime_fiber T P v t p).mp hq
  simp [hp] at hh

theorem zero_row_coprime_core (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (p : ↥P) (hp : v p = 0) :
    p.val.Coprime (∏ t, patternsProduct T P v t) :=
  Nat.coprime_prod_right_iff.mpr
    (fun t _ => zero_row_coprime_patterns_product T P v hP p hp t)

/-- The zero rows are exactly the primes outside the natural core. -/
theorem zero_row_iff_prime_non_in_core (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hv : ∀ p, admissibleRow (v p)) (p : ↥P) :
    v p = 0 ↔ ¬p.val ∣ ∏ t, patternsProduct T P v t := by
  constructor
  · intro hp hd
    have hc := zero_row_coprime_core T P v hP p hp
    exact (hP p.val p.property).ne_one ((Nat.gcd_eq_left hd).symm.trans hc)
  · intro hp
    by_contra hn
    apply hp
    rw [patterns_product_assembly_eq T P v hv]
    have hd := Finset.dvd_prod_of_mem
      (fun q : ↥P => if v q = 0 then 1 else q.val) (mem_univ p)
    simpa only [if_neg hn] using hd

/-- Exactly the primes still to be sieved out after CRT are also
coprime to the entire progression modulus. -/
theorem zero_row_coprime_total_modulus (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : ℕ) (hPQ : ∀ p ∈ P, p.Coprime Q) (p : ↥P) (hp : v p = 0) :
    p.val.Coprime (Q * ∏ t, patternsProduct T P v t) :=
  Nat.coprime_mul_iff_right.mpr
    ⟨hPQ p.val p.property, zero_row_coprime_core T P v hP p hp⟩

/-- Exact event characterization: prescribed divisors and the full
exclusions of every zero row. The unselected coordinates of a unit
row are automatically clear by offset exclusivity. -/
theorem prime_patterns_eq_iff_patterns_divisor_and_zero_rows (T P : Finset ℕ)
    (v : ↥P → Offset T → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hv : ∀ p, admissibleRow (v p))
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) (n : ℕ) :
    primePatterns T P n = v ↔
      (∀ t : Offset T, patternsProduct T P v t ∣ n + t.val) ∧
      (∀ p : ↥P, v p = 0 → ∀ t : Offset T, ¬p.val ∣ n + t.val) := by
  constructor
  · intro hn
    constructor
    · intro t
      apply (patterns_product_dvd_iff T P v hP t _).mpr
      intro p hp
      have hval : primePatterns T P n p t = 1 := by rw [hn]; exact hp
      by_contra hd
      simp [primePatterns, hd] at hval
    · intro p hp t hd
      have hval : primePatterns T P n p t = 0 := by rw [hn, hp]; rfl
      simp [primePatterns, hd] at hval
  · rintro ⟨hd, hz⟩
    funext p t
    rcases hv p with hp | ⟨u, hu⟩
    · have hnt := hz p hp t
      simp [primePatterns, hnt, hp]
    · have hpu : v p u = 1 := by rw [hu]; simp [unit]
      have hpdu : p.val ∣ n + u.val :=
        (prime_dvd_patterns_product T P v u p hpu).trans (hd u)
      by_cases htu : t = u
      · subst t
        simp [primePatterns, hpdu, hu, unit]
      · have hnt : ¬p.val ∣ n + t.val := by
          intro hdt
          apply htu
          apply Subtype.ext
          exact divisor_exclusive
            (hdiam p.val p.property t.val t.property u.val u.property) hdt hpdu
        simp [primePatterns, hnt, hu, unit, htu]

/-- The full class of an arbitrary admissible pattern, independently of n. -/
def patternsClass (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hv : ∀ p, admissibleRow (v p))
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) :
    Fin (Q * ∏ t, patternsProduct T P v t) :=
  totalClass Q hQ (patternsProduct T P v) (patterns_product_pos T P v hP)
    (patterns_product_pairwise T P v hP hv)
    (fun t => (patterns_product_coprime_modulus T P v Q hPQ t).symm) s
    (fun t => site _ (patterns_product_pos T P v hP t) t.val)

theorem patterns_class_exactly (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hv : ∀ p, admissibleRow (v p))
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) (n : ℕ) :
    (n % Q = s.val ∧ ∀ t : Offset T, patternsProduct T P v t ∣ n + t.val) ↔
      n % (Q * ∏ t, patternsProduct T P v t) = (patternsClass T P v hP hv Q hQ hPQ s).val :=
  shift_progression_exactly T Q hQ (patternsProduct T P v) (patterns_product_pos T P v hP)
    (patterns_product_pairwise T P v hP hv)
    (fun t => (patterns_product_coprime_modulus T P v Q hPQ t).symm) s n

/-- The full atom event is exactly one fixed CRT progression in which
the zero row primes must avoid every shift. -/
theorem atom_iff_crt_and_zero_rows (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hv : ∀ p, admissibleRow (v p))
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) (n : ℕ) :
    (n % Q = s.val ∧ primePatterns T P n = v) ↔
      n % (Q * ∏ t, patternsProduct T P v t) = (patternsClass T P v hP hv Q hQ hPQ s).val ∧
      (∀ p : ↥P, v p = 0 → ∀ t : Offset T, ¬p.val ∣ n + t.val) := by
  rw [prime_patterns_eq_iff_patterns_divisor_and_zero_rows T P v hP hv hdiam n,
    ← and_assoc, patterns_class_exactly T P v hP hv Q hQ hPQ s n]

/-- The literal paper form: all primes outside D_c must avoid every
shift; the prescribed divisors are already incorporated into CRT. -/
theorem atom_iff_crt_and_core_prohibitions (T P : Finset ℕ) (v : ↥P → Offset T → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hv : ∀ p, admissibleRow (v p))
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) (n : ℕ) :
    (n % Q = s.val ∧ primePatterns T P n = v) ↔
      n % (Q * ∏ t, patternsProduct T P v t) = (patternsClass T P v hP hv Q hQ hPQ s).val ∧
      (∀ p : ↥P, ¬p.val ∣ (∏ t, patternsProduct T P v t) →
        ∀ t : Offset T, ¬p.val ∣ n + t.val) := by
  rw [atom_iff_crt_and_zero_rows T P v hP hv hdiam Q hQ hPQ s n]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  rw [zero_row_iff_prime_non_in_core T P v hP hv p]

#print axioms patterns_product_squarefree
#print axioms patterns_product_pairwise
#print axioms core_eq_patterns_product
#print axioms prime_patterns_eq_iff_patterns_divisor_and_zero_rows
#print axioms atom_iff_crt_and_zero_rows
#print axioms zero_row_coprime_total_modulus
#print axioms atom_iff_crt_and_core_prohibitions

end LambertDigits.Arithmetic.Model.ModelImport
