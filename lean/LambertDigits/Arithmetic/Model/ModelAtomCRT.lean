import LambertDigits.Arithmetic.Model.ModelPrimeProducts
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The unique progression of a small atom

Positive pairwise coprime atom
coordinates and the initial class determine exactly one residue
class modulo Q times their product. This module asserts no sieve
estimate and removes no initial class from the underlying sample.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

variable {I : Type*} [Fintype I]

/-- Congruence modulo a finite coprime product is exactly the system
of its individual congruences. -/
theorem mod_eq_families_product_iff (d : I → ℕ)
    (hcop : Pairwise (fun i j => (d i).Coprime (d j))) (n m : ℕ) :
    Nat.ModEq (∏ i, d i) n m ↔ ∀ i, Nat.ModEq (d i) n m := by
  classical
  have hl : (univ.toList : List I).Pairwise (fun i j => (d i).Coprime (d j)) :=
    List.Nodup.pairwise_of_forall_ne (nodup_toList univ)
      (fun i _ j _ hij => hcop hij)
  simpa only [prod_map_toList, mem_toList, mem_univ, forall_const] using
    (Nat.modEq_list_map_prod_iff (a := n) (b := m) hl)

/-- The representative class for the atom coordinates alone, including
the empty coordinate type with product one. -/
def familiesClass (d : I → ℕ) (hpos : ∀ i, 0 < d i)
    (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (a : ∀ i, Fin (d i)) : Fin (∏ i, d i) := by
  classical
  let hne : ∀ i ∈ (univ : Finset I), d i ≠ 0 := fun i _ => (hpos i).ne'
  let hp : Set.Pairwise (↑(univ : Finset I)) (fun i j => (d i).Coprime (d j)) :=
    fun _ _ _ _ hij => hcop hij
  exact ⟨Nat.chineseRemainderOfFinset (fun i => (a i).val) d univ hne hp,
    Nat.chineseRemainderOfFinset_lt_prod (fun i => (a i).val) d hne hp⟩

theorem families_class_mod_eq (d : I → ℕ) (hpos : ∀ i, 0 < d i)
    (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (a : ∀ i, Fin (d i)) (i : I) :
    Nat.ModEq (d i) (familiesClass d hpos hcop a).val (a i).val := by
  exact (Nat.chineseRemainderOfFinset (fun i => (a i).val) d univ
    (fun j _ => (hpos j).ne') (fun _ _ _ _ hij => hcop hij)).property i (mem_univ i)

theorem families_class_exactly (d : I → ℕ) (hpos : ∀ i, 0 < d i)
    (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (a : ∀ i, Fin (d i)) (n : ℕ) :
    (∀ i, Nat.ModEq (d i) n (a i).val) ↔
      Nat.ModEq (∏ i, d i) n (familiesClass d hpos hcop a).val := by
  rw [mod_eq_families_product_iff d hcop]
  constructor
  · intro hn i
    exact (hn i).trans (families_class_mod_eq d hpos hcop a i).symm
  · intro hn i
    exact (hn i).trans (families_class_mod_eq d hpos hcop a i)

/-- The entire residue class, including the initial modulus Q. -/
def totalClass (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ) (hpos : ∀ i, 0 < d i)
    (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) :
    Fin (Q * ∏ i, d i) := by
  have hp : 0 < ∏ i, d i := prod_pos (fun i _ => hpos i)
  have hc : Q.Coprime (∏ i, d i) :=
    Nat.coprime_prod_right_iff.mpr (fun i _ => hQcop i)
  exact ⟨Nat.chineseRemainder hc s.val (familiesClass d hpos hcop a).val,
    Nat.chineseRemainder_lt_mul hc s.val (familiesClass d hpos hcop a).val
      hQ.ne' hp.ne'⟩

theorem total_class_initial (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) :
    Nat.ModEq Q (totalClass Q hQ d hpos hcop hQcop s a).val s.val := by
  exact (Nat.chineseRemainder
    (Nat.coprime_prod_right_iff.mpr (fun i _ => hQcop i))
    s.val (familiesClass d hpos hcop a).val).property.1

theorem total_class_coordinate (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) (i : I) :
    Nat.ModEq (d i) (totalClass Q hQ d hpos hcop hQcop s a).val (a i).val := by
  have hc : Q.Coprime (∏ i, d i) :=
    Nat.coprime_prod_right_iff.mpr (fun i _ => hQcop i)
  have hm := (Nat.chineseRemainder hc
    s.val (familiesClass d hpos hcop a).val).property.2
  exact ((mod_eq_families_product_iff d hcop _ _).mp hm i).trans
    (families_class_mod_eq d hpos hcop a i)

/-- Exact identification of the progression for every n, without
asymptotic error or an additional restriction on the initial class. -/
theorem total_class_exactly (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) (n : ℕ) :
    (Nat.ModEq Q n s.val ∧ ∀ i, Nat.ModEq (d i) n (a i).val) ↔
      Nat.ModEq (Q * ∏ i, d i) n (totalClass Q hQ d hpos hcop hQcop s a).val := by
  have hc : Q.Coprime (∏ i, d i) :=
    Nat.coprime_prod_right_iff.mpr (fun i _ => hQcop i)
  constructor
  · rintro ⟨hns, hna⟩
    exact Nat.chineseRemainder_modEq_unique hc hns
      ((families_class_exactly d hpos hcop a n).mp hna)
  · intro hn
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hn
    exact ⟨hh.1.trans (total_class_initial Q hQ d hpos hcop hQcop s a),
      fun i => ((mod_eq_families_product_iff d hcop _ _).mp hh.2 i).trans
        (total_class_coordinate Q hQ d hpos hcop hQcop s a i)⟩

/-- The same statement in directly countable form using natural residues. -/
theorem total_class_mod_exactly (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) (n : ℕ) :
    (n % Q = s.val ∧ ∀ i, n % d i = (a i).val) ↔
      n % (Q * ∏ i, d i) = (totalClass Q hQ d hpos hcop hQcop s a).val := by
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt,
    Nat.mod_eq_of_lt (a _).isLt,
    Nat.mod_eq_of_lt (totalClass Q hQ d hpos hcop hQcop s a).isLt] using
    total_class_exactly Q hQ d hpos hcop hQcop s a n

theorem total_class_unique (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i))
    (r : Fin (Q * ∏ i, d i))
    (hr : Nat.ModEq Q r.val s.val ∧ ∀ i, Nat.ModEq (d i) r.val (a i).val) :
    r = totalClass Q hQ d hpos hcop hQcop s a := by
  apply Fin.ext
  exact ((total_class_exactly Q hQ d hpos hcop hQcop s a r.val).mp hr).eq_of_lt_of_lt
    r.isLt (totalClass Q hQ d hpos hcop hQcop s a).isLt

/-- Existence and uniqueness as a closed CRT theorem. -/
theorem exists_exactly_one_total_class (Q : ℕ) (hQ : 0 < Q) (d : I → ℕ)
    (hpos : ∀ i, 0 < d i) (hcop : Pairwise (fun i j => (d i).Coprime (d j)))
    (hQcop : ∀ i, Q.Coprime (d i)) (s : Fin Q) (a : ∀ i, Fin (d i)) :
    ∃! r : Fin (Q * ∏ i, d i),
      Nat.ModEq Q r.val s.val ∧ ∀ i, Nat.ModEq (d i) r.val (a i).val := by
  refine ⟨totalClass Q hQ d hpos hcop hQcop s a, ?_, ?_⟩
  · exact ⟨total_class_initial Q hQ d hpos hcop hQcop s a,
      total_class_coordinate Q hQ d hpos hcop hQcop s a⟩
  · intro r hr
    exact total_class_unique Q hQ d hpos hcop hQcop s a r hr

/-- For divisibility conditions at shifts, the CRT residues are exactly
the previously identified additive negatives. Only the prescribed divisors
are represented here; additional prime divisors are not sieved out. -/
theorem shift_progression_exactly (T : Finset ℕ) (Q : ℕ) (hQ : 0 < Q)
    (d : Offset T → ℕ) (hpos : ∀ t, 0 < d t)
    (hcop : Pairwise (fun t u => (d t).Coprime (d u)))
    (hQcop : ∀ t, Q.Coprime (d t)) (s : Fin Q) (n : ℕ) :
    (n % Q = s.val ∧ ∀ t : Offset T, d t ∣ n + t.val) ↔
      n % (Q * ∏ t, d t) =
        (totalClass Q hQ d hpos hcop hQcop s
          (fun t => site (d t) (hpos t) t.val)).val := by
  rw [← total_class_mod_exactly]
  apply and_congr_right
  intro _
  exact forall_congr' (fun t => divisible_iff_site (d t) (hpos t) n t.val)

/-- The concrete application to the established squarefree prime products.
Parameter n₀ selects the products; the progression describes the divisibility
conditions for these fixed products at every further n. -/
theorem prime_product_progression (T P : Finset ℕ) (n₀ Q : ℕ) (hQ : 0 < Q)
    (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (hPQ : ∀ p ∈ P, p.Coprime Q) (s : Fin Q) :
    ∃ r : Fin (Q * ∏ t : Offset T, primeProduct P n₀ t.val),
      ∀ n : ℕ, (n % Q = s.val ∧
        ∀ t : Offset T, primeProduct P n₀ t.val ∣ n + t.val) ↔
        n % (Q * ∏ t : Offset T, primeProduct P n₀ t.val) = r.val := by
  let d : Offset T → ℕ := fun t => primeProduct P n₀ t.val
  have hp : ∀ t, 0 < d t := fun t => prime_product_pos P n₀ t.val hP
  have hc : Pairwise (fun t u => (d t).Coprime (d u)) :=
    prime_product_pairwise T P n₀ hP hdiam
  have hQc : ∀ t, Q.Coprime (d t) := fun t =>
    (prime_product_coprime_modulus P n₀ t.val Q hPQ).symm
  refine ⟨totalClass Q hQ d hp hc hQc s (fun t => site (d t) (hp t) t.val), ?_⟩
  intro n
  exact shift_progression_exactly T Q hQ d hp hc hQc s n

#print axioms total_class_exactly
#print axioms total_class_mod_exactly
#print axioms exists_exactly_one_total_class
#print axioms prime_product_progression

end LambertDigits.Arithmetic.Model.ModelImport
