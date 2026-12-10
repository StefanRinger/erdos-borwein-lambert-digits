import LambertDigits.Sieve.ProgressionComparison

/-!
# Simultaneously prescribed prime residue classes on an actual index interval

For each prime, arbitrary pairwise distinct residue classes may be
prescribed. The finite interval is exactly `range X`; the main term uses
its actual cardinality `X`. The selection functions give a disjoint
partition into CRT classes. Empty prime or coordinate sets and `X = 0`
are included without additional assumptions.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

set_option backward.isDefEq.respectTransparency false

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelBandExpansion

/-- The sharp residue class error on the unchanged interval `[0,X)`. -/
theorem range_modEq_card_error (X d s : ℕ) (hd : 0 < d) :
    |(((range X).filter fun n => Nat.ModEq d n s).card : ℝ) - (X : ℝ) / d| < 1 := by
  let u : ℚ := ((X : ℚ) - s) / d
  let v : ℚ := (0 - (s : ℚ)) / d
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hvu : v ≤ u := by
    apply div_le_div_of_nonneg_right _ hdq.le
    exact sub_le_sub_right (Nat.cast_nonneg X) _
  have hceil : ⌈v⌉ ≤ ⌈u⌉ := Int.ceil_mono hvu
  have hcount : (((range X).filter fun n => Nat.ModEq d n s).card : ℤ) =
      ⌈u⌉ - ⌈v⌉ := by
    have hc := Nat.Ico_filter_modEq_card 0 X hd s
    rw [Nat.Ico_zero_eq_range] at hc
    change (((range X).filter fun n => Nat.ModEq d n s).card : ℤ) =
      max (⌈u⌉ - ⌈v⌉) 0 at hc
    exact hc.trans (max_eq_left (sub_nonneg.mpr hceil))
  have hc : (((range X).filter fun n => Nat.ModEq d n s).card : ℚ) =
      (⌈u⌉ : ℚ) - ⌈v⌉ := by exact_mod_cast hcount
  have huv : u - v = (X : ℚ) / d := by dsimp [u, v]; ring
  have hu0 := Int.le_ceil u
  have hu1 := Int.ceil_lt_add_one u
  have hv0 := Int.le_ceil v
  have hv1 := Int.ceil_lt_add_one v
  have hrat : |(((range X).filter fun n => Nat.ModEq d n s).card : ℚ) -
      (X : ℚ) / d| < 1 := by
    rw [hc, ← huv]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcast : ((|(((range X).filter fun n => Nat.ModEq d n s).card : ℚ) -
      (X : ℚ) / d| : ℚ) : ℝ) < (1 : ℚ) := Rat.cast_lt.mpr hrat
  simpa using hcast

variable {I : Type} [Fintype I]

/-- All selected primes hit one of their prescribed classes. -/
def generalHitsSample (X : ℕ) (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) : Finset ℕ :=
  (range X).filter (fun n => ∀ p : ↥P, ∃ i : I, n % p.val = (r p i).val)

/-- The unchanged subsample for a specific selection of classes. -/
def residueClassesSelectionSample (X : ℕ) (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) (a : ↥P → I) : Finset ℕ :=
  (range X).filter (fun n => ∀ p : ↥P, n % p.val = (r p (a p)).val)

omit [Fintype I] in
/-- Every selection is described by a single actual CRT class. -/
theorem residue_classes_selection_sample_eq_class (X : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ∀ p : ↥P, I → Fin p.val) (a : ↥P → I) :
    residueClassesSelectionSample X P r a =
      (range X).filter (fun n => Nat.ModEq (primeModulus P) n
        (familiesClass (fun p : ↥P => p.val)
          (fun p => (hP p.val p.property).pos) (prime_family_coprime P hP)
          (fun p => r p (a p))).val) := by
  apply filter_congr
  intro n _hn
  have hc := families_class_exactly (fun p : ↥P => p.val)
    (fun p => (hP p.val p.property).pos) (prime_family_coprime P hP)
    (fun p => r p (a p)) n
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (r _ _).isLt, primeModulus] using hc

omit [Fintype I] in
/-- The error for each individual selection is strictly less than one. -/
theorem residue_classes_selection_sample_card_error (X : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ∀ p : ↥P, I → Fin p.val) (a : ↥P → I) :
    |((residueClassesSelectionSample X P r a).card : ℝ) - (X : ℝ) / primeModulus P| < 1 := by
  rw [residue_classes_selection_sample_eq_class X P hP r a]
  exact range_modEq_card_error X (primeModulus P) _ (prime_modulus_pos P hP)

/-- The finite union includes all hits, even for empty index sets. -/
theorem general_hits_sample_eq_bi_union (X : ℕ) (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) :
    generalHitsSample X P r =
      univ.biUnion (fun a : ↥P → I => residueClassesSelectionSample X P r a) := by
  ext n
  simp only [generalHitsSample, residueClassesSelectionSample, mem_filter,
    mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨hn, hall⟩
    choose a ha using hall
    exact ⟨a, hn, ha⟩
  · rintro ⟨a, hn, ha⟩
    exact ⟨hn, fun p => ⟨a p, ha p⟩⟩

omit [Fintype I] in
/-- Injective residue families make distinct selection functions disjoint. -/
theorem residue_classes_selection_samples_disjoint (X : ℕ) (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) (hr : ∀ p, Function.Injective (r p)) :
    Pairwise (fun a b : ↥P → I =>
      Disjoint (residueClassesSelectionSample X P r a) (residueClassesSelectionSample X P r b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro n hna hnb
  have ha := (mem_filter.mp hna).2
  have hb := (mem_filter.mp hnb).2
  apply hab
  funext p
  exact hr p (Fin.ext ((ha p).symm.trans (hb p)))

/-- The actual number of hits is the sum of the disjoint class counts. -/
theorem general_hits_sample_card_eq_sum (X : ℕ) (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) (hr : ∀ p, Function.Injective (r p)) :
    (generalHitsSample X P r).card =
      ∑ a : ↥P → I, (residueClassesSelectionSample X P r a).card := by
  rw [general_hits_sample_eq_bi_union X P r]
  apply card_biUnion
  intro a _ b _ hab
  exact residue_classes_selection_samples_disjoint X P r hr hab

/-- Rewriting the common main term without a nonemptiness hypothesis. -/
theorem general_prime_modulus_main_term (X : ℝ) (P : Finset ℕ) (R : ℕ) :
    (R : ℝ) ^ P.card * (X / primeModulus P) =
      X * ∏ p ∈ P, ((R : ℝ) / p) := by
  have hp : (primeModulus P : ℝ) = ∏ p ∈ P, (p : ℝ) := by
    unfold primeModulus
    rw [Nat.cast_prod]
    exact Finset.prod_coe_sort P (fun p : ℕ => (p : ℝ))
  rw [hp, prod_div_distrib, prod_const]
  ring

/-- General CRT subset counting on `[0,X)`. The error constant counts
exactly the `|I|^|P|` possible selection functions. -/
theorem general_progression_counting (X : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ∀ p : ↥P, I → Fin p.val)
    (hr : ∀ p, Function.Injective (r p)) :
    |(((range X).filter (fun n => ∀ p : ↥P, ∃ i : I,
        n % p.val = (r p i).val)).card : ℝ) -
      (X : ℝ) * ∏ p ∈ P, ((Fintype.card I : ℝ) / p)| ≤
        (Fintype.card I : ℝ) ^ P.card := by
  change |((generalHitsSample X P r).card : ℝ) -
    (X : ℝ) * ∏ p ∈ P, ((Fintype.card I : ℝ) / p)| ≤ _
  have hc := general_hits_sample_card_eq_sum X P r hr
  have hsum : ((generalHitsSample X P r).card : ℝ) =
      ∑ a : ↥P → I, ((residueClassesSelectionSample X P r a).card : ℝ) := by
    exact_mod_cast hc
  rw [hsum, ← general_prime_modulus_main_term]
  have hconst : (∑ _a : ↥P → I, (X : ℝ) / primeModulus P) =
      (Fintype.card I : ℝ) ^ P.card * ((X : ℝ) / primeModulus P) := by
    simp
  rw [← hconst, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a : ↥P → I,
        |((residueClassesSelectionSample X P r a).card : ℝ) - (X : ℝ) / primeModulus P| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ↥P → I, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      exact (residue_classes_selection_sample_card_error X P hP r a).le
    _ = _ := by simp

/-- The hit predicate on natural prime indices. It is false outside the
prescribed prime set; every subset reads the same family of residue classes. -/
def residueClassesHits (P : Finset ℕ) (r : ∀ p : ↥P, I → Fin p.val)
    (n p : ℕ) : Prop :=
  ∃ hp : p ∈ P, ∃ i : I, n % p = (r ⟨p, hp⟩ i).val

omit [Fintype I] in
@[simp] theorem residue_classes_hits_val (P : Finset ℕ)
    (r : ∀ p : ↥P, I → Fin p.val) (n : ℕ) (p : ↥P) :
    residueClassesHits P r n p.val ↔ ∃ i : I, n % p.val = (r p i).val := by
  constructor
  · rintro ⟨_hp, i, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨p.property, i, hi⟩

/-- The indicator form of a subset has exactly the same hit event. -/
theorem all_hits_residue_classes_eq (P S : Finset ℕ) (hSP : S ⊆ P)
    (r : ∀ p : ↥P, I → Fin p.val) (n : ℕ) :
    allHits S (residueClassesHits P r n) =
      if ∀ p : ↥S, ∃ i : I, n % p.val = (r ⟨p.val, hSP p.property⟩ i).val
        then (1 : ℝ) else 0 := by
  have hh : (∀ p ∈ S, residueClassesHits P r n p) ↔
      ∀ p : ↥S, ∃ i : I, n % p.val = (r ⟨p.val, hSP p.property⟩ i).val := by
    constructor
    · intro h p
      exact (residue_classes_hits_val P r n ⟨p.val, hSP p.property⟩).mp
        (h p.val p.property)
    · intro h p hp
      exact (residue_classes_hits_val P r n ⟨p, hSP hp⟩).mpr (h ⟨p, hp⟩)
  simp only [allHits, hh]

/-- The subset count needed for Bonferroni on the actual index interval.
All subsets use the same hit predicate of the entire prime family. -/
theorem all_hits_residue_classes_sum_error (X : ℕ) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hSP : S ⊆ P)
    (r : ∀ p : ↥P, I → Fin p.val) (hr : ∀ p, Function.Injective (r p)) :
    |(∑ n ∈ range X, allHits S (residueClassesHits P r n)) -
      (X : ℝ) * ∏ p ∈ S, ((Fintype.card I : ℝ) / p)| ≤
        (Fintype.card I : ℝ) ^ S.card := by
  have hc : (∑ n ∈ range X, allHits S (residueClassesHits P r n)) =
      (((range X).filter (fun n => ∀ p : ↥S, ∃ i : I,
        n % p.val = (r ⟨p.val, hSP p.property⟩ i).val)).card : ℝ) := by
    rw [natCast_card_filter]
    apply sum_congr rfl
    intro n _hn
    exact all_hits_residue_classes_eq P S hSP r n
  rw [hc]
  exact general_progression_counting X S (fun p hp => hP p (hSP hp))
    (fun p => r ⟨p.val, hSP p.property⟩) (fun p => hr ⟨p.val, hSP p.property⟩)

#print axioms range_modEq_card_error
#print axioms residue_classes_selection_sample_card_error
#print axioms general_progression_counting
#print axioms all_hits_residue_classes_sum_error

end LambertDigits.Sieve
