import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.ProbabilityImports
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # The arithmetic inputs to the framework

Paper Section: unsharedness and local structure in the omega case.
The decomposition uses the actual prime divisors of d*m.
No independence between counts and remainder is introduced.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- No prime divisor up to and including D. -/
def isRough (D x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ D → ¬ p ∣ x

/-- Paper Lemma unshared, deterministic part, without probabilistic assumptions. -/
theorem unpartitioned_of_rough {D d x : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (hx : isRough D x) :
    LambertDigits.Digits.Foundation.Pivot.IsUnshared D d x := by
  apply LambertDigits.Digits.Foundation.Pivot.unshared_of_no_shared_witness hd
  rintro ⟨g, b, hgd, hbx, hb, _hcop, _hlo, hhi⟩
  have hdpos : 0 < d := by obtain ⟨h, _⟩ := hd; omega
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgd hdpos
  have hbD : b ≤ D := (Nat.le_mul_of_pos_left b hgpos).trans hhi
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  exact hx p hp ((Nat.le_of_dvd (by omega : 0 < b) hpb).trans hbD) (hpb.trans hbx)

/-- The roughness condition stays true on the entire original progression. -/
theorem rough_of_mod_eq {D Q x y : ℕ} (hQ : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ Q)
    (hxy : Nat.ModEq Q x y) (hy : isRough D y) : isRough D x := by
  intro p hp hpD hpx
  exact hy p hp hpD ((hxy.dvd_iff (hQ p hp hpD)).mp hpx)

/-- The distinct prime divisors actually counted by the window primes. -/
def windowCount (P : Finset ℕ) (n : ℕ) : ℕ := (n.primeFactors ∩ P).card

/-- Large prime divisors outside the window; in the additive case every prime is active. -/
def remainderCount (D : ℕ) (P : Finset ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => D < p ∧ p ∉ P).card

/-- The small term depends on the row, even at a jointly read offset. -/
def smallCount (D m : ℕ) : ℕ := (m.primeFactors.filter fun p => p ≤ D).card

theorem omega_eq_prime_divisor_card (m : ℕ) :
    ArithmeticFunction.cardDistinctFactors m = m.primeFactors.card := by
  simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors,
    List.card_toFinset]

theorem large_prime_divisor_mul {D d m p : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hm : 0 < m) (hpD : D < p) :
    p ∈ (d * m).primeFactors ↔ p ∈ m.primeFactors := by
  constructor
  · intro h
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp h
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, ?_, hm.ne'⟩
    rcases hp.dvd_mul.mp hdiv with hpd | hpm
    · exact False.elim ((not_le_of_gt hpD) ((Nat.le_of_dvd hd hpd).trans hdD))
    · exact hpm
  · intro h
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hdiv d,
      (Nat.mul_pos hd hm).ne'⟩

theorem window_count_mul {D d m : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m)
    (hP : ∀ p ∈ P, D < p) : windowCount P (d * m) = windowCount P m := by
  unfold windowCount
  congr 1
  ext p
  by_cases hp : p ∈ P
  · simp only [mem_inter, hp, and_true]
    exact large_prime_divisor_mul hd hdD hm (hP p hp)
  · simp [hp]

theorem remainder_count_mul {D d m : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) :
    remainderCount D P (d * m) = remainderCount D P m := by
  unfold remainderCount
  congr 1
  ext p
  by_cases hp : D < p
  · simp only [mem_filter]
    rw [large_prime_divisor_mul hd hdD hm hp]
  · simp [hp]

/-- The small-prime correction vanishes at a rough cofactor. -/
theorem small_count_eq_zero_of_rough {D m : ℕ} (hm : isRough D m) :
    smallCount D m = 0 := by
  unfold smallCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hmem, hle⟩ := mem_filter.mp hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
  exact hm p hprime hle hdvd

/-- Exact three-way prime partition, with no squarefreeness assumption. -/
theorem omega_three_way_split (D m : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, D < p) :
    ArithmeticFunction.cardDistinctFactors m =
      windowCount P m + remainderCount D P m + smallCount D m := by
  let Z := m.primeFactors ∩ P
  let V := m.primeFactors.filter fun p => D < p ∧ p ∉ P
  let C := m.primeFactors.filter fun p => p ≤ D
  have hZV : Disjoint Z V := by
    apply disjoint_left.mpr
    intro p hpZ hpV
    exact (mem_filter.mp hpV).2.2 (mem_inter.mp hpZ).2
  have hZVC : Disjoint (Z ∪ V) C := by
    apply disjoint_left.mpr
    intro p hp hpC
    have hle := (mem_filter.mp hpC).2
    rcases mem_union.mp hp with hpZ | hpV
    · exact (not_lt_of_ge hle) (hP p (mem_inter.mp hpZ).2)
    · exact (not_lt_of_ge hle) (mem_filter.mp hpV).2.1
  have hsplit : m.primeFactors = (Z ∪ V) ∪ C := by
    ext p
    constructor
    · intro hp
      by_cases hpP : p ∈ P
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hp, hpP⟩))))
      · by_cases hpD : D < p
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
            (mem_filter.mpr ⟨hp, hpD, hpP⟩))))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, Nat.le_of_not_gt hpD⟩))
    · intro hp
      rcases mem_union.mp hp with hpZV | hpC
      · rcases mem_union.mp hpZV with hpZ | hpV
        · exact (mem_inter.mp hpZ).1
        · exact (mem_filter.mp hpV).1
      · exact (mem_filter.mp hpC).1
  change ArithmeticFunction.cardDistinctFactors m = Z.card + V.card + C.card
  rw [omega_eq_prime_divisor_card, hsplit, card_union_of_disjoint hZVC,
    card_union_of_disjoint hZV]

/-- Paper Lemma, full-prime omega case at an actual site n+t=d*m.
-/
theorem structure_omega {D d m : ℕ} (P : Finset ℕ)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m)
    (hP : ∀ p ∈ P, D < p) :
    ArithmeticFunction.cardDistinctFactors m =
      windowCount P (d * m) + remainderCount D P (d * m) + smallCount D m := by
  rw [window_count_mul P hd hdD hm hP, remainder_count_mul P hd hdD hm]
  exact omega_three_way_split D m P hP

/-- The small-prime correction depends only on the fixed source residue. -/
theorem small_count_constant {D d Q m m' : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hm' : 0 < m')
    (hQ : ∀ p : ℕ, p.Prime → p ≤ D → d * p ∣ Q)
    (hmod : Nat.ModEq Q (d * m) (d * m')) :
    smallCount D m = smallCount D m' := by
  unfold smallCount
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · by_cases hpD : p ≤ D
    · have heq : Nat.ModEq p m m' :=
        Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.of_dvd (hQ p hp hpD) hmod)
      simp only [hp, hpD, true_and, and_true]
      constructor
      · rintro ⟨hdiv, _⟩
        exact ⟨(heq.dvd_iff (dvd_refl p)).mp hdiv, hm'.ne'⟩
      · rintro ⟨hdiv, _⟩
        exact ⟨(heq.dvd_iff (dvd_refl p)).mpr hdiv, hm.ne'⟩
    · simp [hpD]
  · simp [hp]

#print axioms unpartitioned_of_rough
#print axioms structure_omega
#print axioms small_count_constant

end LambertDigits.Foundations.Entropy
