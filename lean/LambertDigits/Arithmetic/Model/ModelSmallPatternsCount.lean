import LambertDigits.Arithmetic.Model.ModelPatternsSupport
import LambertDigits.Arithmetic.Model.ModelAtomCount

/-!
# The number of small valid prime atoms

Each selected prime factor receives
exactly one of R colors. Its prime product uniquely determines the
selected prime set. The calculation concerns the actual finite
pattern support; it uses neither a sieve contract nor an arithmetic
model law.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelLargeAtoms

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 1000000

def codeSupport (c : J → Option I) : Finset J :=
  univ.filter (fun j => c j ≠ none)

@[simp] theorem mem_codeSupport (c : J → Option I) (j : J) :
    j ∈ codeSupport c ↔ c j ≠ none := by
  simp [codeSupport]

/-- A color assignment on S, extended by the null code off S. -/
def codeOn (S : Finset J) (f : ↥S → I) (j : J) : Option I :=
  if h : j ∈ S then some (f ⟨j, h⟩) else none

theorem code_support_code_on (S : Finset J) (f : ↥S → I) :
    codeSupport (codeOn S f) = S := by
  ext j
  by_cases hj : j ∈ S <;> simp [codeOn, hj]

theorem code_on_injective (S : Finset J) :
    Function.Injective (codeOn (I := I) S) := by
  intro f g h
  funext j
  have hh := congrFun h j.val
  simpa [codeOn, j.property] using hh

theorem code_support_fiber_eq_image (S : Finset J) :
    (univ.filter fun c : J → Option I => codeSupport c = S) =
      univ.image (codeOn (I := I) S) := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hc
    let f : ↥S → I := fun j => (c j.val).get (Option.isSome_iff_ne_none.mpr
      ((mem_codeSupport c j.val).mp (hc.symm ▸ j.property)))
    refine ⟨f, ?_⟩
    funext j
    by_cases hj : j ∈ S
    · simp only [codeOn, dif_pos hj]
      exact Option.some_get _
    · have hnone : c j = none := by
        by_contra h
        apply hj
        rw [← hc]
        exact (mem_codeSupport c j).mpr h
      simp [codeOn, hj, hnone]
  · rintro ⟨f, rfl⟩
    exact code_support_code_on S f

/-- Exactly R^|S| codes use the prescribed subset S. This includes R=0. -/
theorem code_support_fiber_card (S : Finset J) :
    (univ.filter fun c : J → Option I => codeSupport c = S).card =
      (Fintype.card I) ^ S.card := by
  rw [code_support_fiber_eq_image, card_image_of_injective _ (code_on_injective S),
    card_univ, Fintype.card_fun, Fintype.card_coe]

def codePrimeSupport (P : Finset ℕ) (c : ↥P → Option I) : Finset ℕ :=
  (codeSupport c).image Subtype.val

def codeCore (P : Finset ℕ) (c : ↥P → Option I) : ℕ :=
  ∏ p ∈ codePrimeSupport P c, p

theorem code_prime_support_subset (P : Finset ℕ) (c : ↥P → Option I) :
    codePrimeSupport P c ⊆ P := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := mem_image.mp hp
  exact q.property

@[simp] theorem val_mem_code_prime_support (P : Finset ℕ) (c : ↥P → Option I)
    (p : ↥P) : p.val ∈ codePrimeSupport P c ↔ p ∈ codeSupport c := by
  simp only [codePrimeSupport, mem_image]
  constructor
  · rintro ⟨q, hq, hp⟩
    have : q = p := Subtype.ext hp
    simpa only [this] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩

theorem codeCore_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (c : ↥P → Option I) : 0 < codeCore P c :=
  prod_pos (fun p hp => (hP p (code_prime_support_subset P c hp)).pos)

theorem codeCore_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (c : ↥P → Option I) : (codeCore P c).primeFactors = codePrimeSupport P c :=
  Nat.primeFactors_prod (fun p hp => hP p (code_prime_support_subset P c hp))

theorem codeCore_eq_imp_support_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (c d : ↥P → Option I) (h : codeCore P c = codeCore P d) :
    codeSupport c = codeSupport d := by
  have hs := congrArg Nat.primeFactors h
  rw [codeCore_primeFactors P hP c, codeCore_primeFactors P hP d] at hs
  ext p
  rw [← val_mem_code_prime_support P c p, ← val_mem_code_prime_support P d p, hs]

theorem codeCore_omega (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (c : ↥P → Option I) : omega (codeCore P c) = (codeSupport c).card := by
  rw [array_omega_eq_card, codeCore_primeFactors P hP c, codePrimeSupport,
    card_image_of_injective _ Subtype.val_injective]

theorem rows_code_eq_zero_iff (c : Option I) : rowsCode c = 0 ↔ c = none := by
  cases c with
  | none => simp [rowsCode]
  | some i => simp [rowsCode, ModelOnePrime.unit_ne_zero]

theorem core_patterns_code (P : Finset ℕ) (c : ↥P → Option I) :
    core (fun p : ↥P => (p.val : ℝ)) (patternsCode c) = (codeCore P c : ℝ) := by
  unfold core codeCore codePrimeSupport
  rw [Nat.cast_prod, prod_image]
  · rw [codeSupport, prod_filter]
    apply prod_congr rfl
    intro p _
    simp only [coreFactor, patternsCode, rows_code_eq_zero_iff]
    by_cases h : c p = none <;> simp [h]
  · intro a _ b _ h
    exact Subtype.ext h

/-- A fixed natural Core permits at most R^ω(d) valid colorings. -/
theorem code_core_fiber_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (d : ℕ) :
    (univ.filter fun c : ↥P → Option I => codeCore P c = d).card ≤
      (Fintype.card I) ^ omega d := by
  by_cases he : (univ.filter fun c : ↥P → Option I => codeCore P c = d).Nonempty
  · obtain ⟨c, hc⟩ := he
    have hcd : codeCore P c = d := (mem_filter.mp hc).2
    calc
      _ ≤ (univ.filter fun a : ↥P → Option I => codeSupport a = codeSupport c).card := by
        apply card_le_card
        intro a ha
        apply mem_filter.mpr
        exact ⟨mem_univ a, codeCore_eq_imp_support_eq P hP a c
          ((mem_filter.mp ha).2.trans hcd.symm)⟩
      _ = (Fintype.card I) ^ (codeSupport c).card := by
        rw [← code_support_fiber_card (I := I) (J := ↥P) (codeSupport c)]
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and]
      _ = (Fintype.card I) ^ omega d := by rw [← codeCore_omega P hP c, hcd]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

/-- Partition the finite code universe by its positive natural Core. -/
theorem small_codes_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℝ) :
    (univ.filter fun c : ↥P → Option I => (codeCore P c : ℝ) ≤ X).card ≤
      ∑ d ∈ Icc 1 ⌊X⌋₊, (Fintype.card I) ^ omega d := by
  let A := univ.filter fun c : ↥P → Option I => (codeCore P c : ℝ) ≤ X
  have hmap : (A : Set (↥P → Option I)).MapsTo (codeCore P) (Icc 1 ⌊X⌋₊) := by
    intro c hc
    exact mem_Icc.mpr ⟨codeCore_pos P hP c, Nat.le_floor ((mem_filter.mp hc).2)⟩
  calc
    A.card = ∑ d ∈ Icc 1 ⌊X⌋₊, (A.filter fun c => codeCore P c = d).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ d ∈ Icc 1 ⌊X⌋₊,
        (univ.filter fun c : ↥P → Option I => codeCore P c = d).card := by
      apply sum_le_sum
      intro d _
      apply card_le_card
      intro c hc
      exact mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    _ ≤ _ := sum_le_sum (fun d _ => code_core_fiber_card_le P hP d)

/-- The actual finite pattern support, with its original real Core cut. -/
theorem small_patterns_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℝ) :
    ((patternsSupport (I := I) (J := ↥P)).filter
      (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ X)).card ≤
        ∑ d ∈ Icc 1 ⌊X⌋₊, (Fintype.card I) ^ omega d := by
  rw [patternsSupport, filter_image, card_image_of_injective _ patterns_code_injective]
  apply le_trans ?_ (small_codes_card_le (I := I) P hP X)
  apply card_le_card
  intro c hc
  simpa only [mem_filter, mem_univ, true_and, core_patterns_code] using hc

theorem small_patterns_card_le_real_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (X : ℝ) :
    (((patternsSupport (I := I) (J := ↥P)).filter
      (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ X)).card : ℝ) ≤
        ∑ d ∈ Icc 1 ⌊X⌋₊, (Fintype.card I : ℝ) ^ omega d := by
  exact_mod_cast small_patterns_card_le (I := I) P hP X

/-- The printed small-atom counting bound, including an empty color set. -/
theorem small_patterns_card_paper (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (N : ℝ) (hN : Real.exp 2 ≤ N) :
    (((patternsSupport (I := I) (J := ↥P)).filter
      (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))).card : ℝ) ≤
        N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ Fintype.card I :=
  (small_patterns_card_le_real_sum P hP _).trans
    (ModelAtomCount.small_core_sum_le (Fintype.card I) N hN)

#print axioms code_support_fiber_card
#print axioms codeCore_eq_imp_support_eq
#print axioms codeCore_omega
#print axioms core_patterns_code
#print axioms small_patterns_card_le
#print axioms small_patterns_card_paper

end LambertDigits.Arithmetic.Model.ModelLargeAtoms

namespace LambertDigits.Arithmetic.Model.ModelImport

open ModelLargeAtoms

/-- The existing prime-pattern support for the actual finite offset set T. -/
theorem small_prime_patterns_card_le (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (X : ℝ) :
    ((patternsSupport (I := Offset T) (J := ↥P)).filter
      (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ X)).card ≤
        ∑ d ∈ Icc 1 ⌊X⌋₊, T.card ^ omega d := by
  simpa only [Offset, Fintype.card_coe] using
    small_patterns_card_le (I := Offset T) P hP X

theorem small_prime_patterns_card_paper (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (hN : Real.exp 2 ≤ N) :
    (((patternsSupport (I := Offset T) (J := ↥P)).filter
      (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))).card : ℝ) ≤
        N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ T.card := by
  simpa only [Offset, Fintype.card_coe] using
    small_patterns_card_paper (I := Offset T) P hP N hN

#print axioms small_prime_patterns_card_le
#print axioms small_prime_patterns_card_paper

end LambertDigits.Arithmetic.Model.ModelImport
