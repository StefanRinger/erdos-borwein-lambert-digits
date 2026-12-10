import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Literal Chinese-remainder fibers for finite sieve intersections

The residue sets and their products are actual finite sets.  This module
constructs the CRT map and proves its exact cardinality, before any
fundamental-lemma weights or asymptotic estimate is introduced.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

variable {ι : Type*} [DecidableEq ι]

theorem modEq_finset_prod_iff (P : Finset ι) (s : ι → ℕ)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (a b : ℕ) :
    Nat.ModEq (∏ i ∈ P, s i) a b ↔ ∀ i ∈ P, Nat.ModEq (s i) a b := by
  revert hpair
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq]; omega
  | @insert i P hi ih =>
    intro hpair
    have hp : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)) :=
      fun x hx y hy hxy => hpair (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy
    have hc : Nat.Coprime (s i) (∏ j ∈ P, s j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hpair (mem_insert_self _ _) (mem_insert_of_mem hj) (by intro h; exact hi (h ▸ hj))
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih hp]
    simp only [mem_insert, forall_eq_or_imp]

noncomputable def crtResidueSet (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ) : Finset ℕ :=
  (range (∏ i ∈ P, s i)).filter (fun x => ∀ i ∈ P, x % s i ∈ A i)

noncomputable def crtRepresentative (P : Finset ι) (s : ι → ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (d : P → ℕ) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i => if h : i ∈ P then d ⟨i, h⟩ else 0) s P hs hpair

theorem crtRepresentative_lt (P : Finset ι) (s : ι → ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (d : P → ℕ) : crtRepresentative P s hs hpair d < ∏ i ∈ P, s i :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ hs hpair

theorem crtRepresentative_modEq (P : Finset ι) (s : ι → ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (d : P → ℕ) (i : P) : Nat.ModEq (s i) (crtRepresentative P s hs hpair d) (d i) := by
  have hh := (Nat.chineseRemainderOfFinset
    (fun i => if h : i ∈ P then d ⟨i, h⟩ else 0) s P hs hpair).property i i.property
  simpa [crtRepresentative] using hh

theorem crtResidueSet_eq_image (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (hA : ∀ i ∈ P, A i ⊆ range (s i)) :
    crtResidueSet P s A = (Fintype.piFinset fun i : P => A i).image (crtRepresentative P s hs hpair) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxrange, hx⟩ := mem_filter.mp hx
    let d : P → ℕ := fun i => x % s i
    have hd : d ∈ Fintype.piFinset (fun i : P => A i) :=
      Fintype.mem_piFinset.mpr (fun i => hx i i.property)
    refine mem_image.mpr ⟨d, hd, ?_⟩
    have hmod : Nat.ModEq (∏ i ∈ P, s i) (crtRepresentative P s hs hpair d) x := by
      apply (modEq_finset_prod_iff P s hpair _ _).mpr
      intro i hi
      exact (crtRepresentative_modEq P s hs hpair d ⟨i, hi⟩).trans (Nat.mod_modEq _ _)
    exact hmod.eq_of_lt_of_lt (crtRepresentative_lt P s hs hpair d) (mem_range.mp hxrange)
  · intro hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (crtRepresentative_lt P s hs hpair d), ?_⟩
    intro i hi
    have hdi := Fintype.mem_piFinset.mp hd ⟨i, hi⟩
    have hlt := mem_range.mp (hA i hi hdi)
    have hh := crtRepresentative_modEq P s hs hpair d ⟨i, hi⟩
    change crtRepresentative P s hs hpair d % s i = d ⟨i, hi⟩ % s i at hh
    rw [hh, Nat.mod_eq_of_lt hlt]
    exact hdi

theorem card_crtResidueSet (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (hA : ∀ i ∈ P, A i ⊆ range (s i)) :
    (crtResidueSet P s A).card = ∏ i ∈ P, (A i).card := by
  rw [crtResidueSet_eq_image P s A hs hpair hA]
  have hinj : Set.InjOn (crtRepresentative P s hs hpair)
      (↑(Fintype.piFinset fun i : P => A i) : Set (P → ℕ)) := by
    intro d hd e he hde
    funext i
    have hdi := Fintype.mem_piFinset.mp hd i
    have hei := Fintype.mem_piFinset.mp he i
    have hmod := (crtRepresentative_modEq P s hs hpair d i).symm.trans
      (hde ▸ crtRepresentative_modEq P s hs hpair e i)
    exact hmod.eq_of_lt_of_lt (mem_range.mp (hA i i.property hdi))
      (mem_range.mp (hA i i.property hei))
  rw [card_image_of_injOn hinj, Fintype.card_piFinset]
  exact prod_attach P (fun i => (A i).card)

theorem card_modular_residues_eq_sum_ap (N m : ℕ) (R : Finset ℕ)
    (hR : R ⊆ range m) :
    ((Ioc N (2 * N)).filter (fun n => n % m ∈ R)).card =
      ∑ a ∈ R, (apClass N m a).card := by
  have hc := card_eq_sum_card_fiberwise
    (s := (Ioc N (2 * N)).filter (fun n => n % m ∈ R)) (t := R)
    (f := fun n => n % m) (fun n hn => (mem_filter.mp hn).2)
  rw [hc]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext n
  simp only [mem_filter, apClass, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hR ha))]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2 ▸ ha⟩, h.2⟩

theorem card_modular_residues_error (N m : ℕ) (hm : 0 < m) (R : Finset ℕ)
    (hR : R ⊆ range m) :
    |(((Ioc N (2 * N)).filter (fun n => n % m ∈ R)).card : ℝ) -
      ((N : ℝ) / m) * R.card| ≤ R.card := by
  rw [card_modular_residues_eq_sum_ap N m R hR]
  push_cast
  have hid : (∑ a ∈ R, ((apClass N m a).card : ℝ)) - ((N : ℝ) / m) * R.card =
      ∑ a ∈ R, (((apClass N m a).card : ℝ) - (N : ℝ) / m) := by
    rw [sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [hid]
  calc
    _ ≤ ∑ a ∈ R, |((apClass N m a).card : ℝ) - (N : ℝ) / m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ R, (1 : ℝ) := sum_le_sum fun _ _ => (apClass_card_error hm).le
    _ = _ := by simp

omit [DecidableEq ι] in
theorem mod_mem_crtResidueSet_iff (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0) (n : ℕ) :
    n % (∏ i ∈ P, s i) ∈ crtResidueSet P s A ↔ ∀ i ∈ P, n % s i ∈ A i := by
  have hm : 0 < ∏ i ∈ P, s i := prod_pos fun i hi => Nat.pos_of_ne_zero (hs i hi)
  simp only [crtResidueSet, mem_filter, mem_range, Nat.mod_lt n hm, true_and]
  constructor <;> intro h i hi
  · simpa only [Nat.mod_mod_of_dvd n (dvd_prod_of_mem s hi)] using h i hi
  · simpa only [Nat.mod_mod_of_dvd n (dvd_prod_of_mem s hi)] using h i hi

/-- The exact CRT product density, with the literal number of residue fibers
as absolute boundary error. No equidistribution or sieve input is assumed. -/
theorem crt_sieve_intersection_count_error (N : ℕ) (P : Finset ι)
    (s : ι → ℕ) (A : ι → Finset ℕ) (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (hA : ∀ i ∈ P, A i ⊆ range (s i)) :
    |(((Ioc N (2 * N)).filter (fun n => ∀ i ∈ P, n % s i ∈ A i)).card : ℝ) -
      ((N : ℝ) / (∏ i ∈ P, s i)) * (∏ i ∈ P, (A i).card)| ≤
        (∏ i ∈ P, (A i).card) := by
  have hm : 0 < ∏ i ∈ P, s i := prod_pos fun i hi => Nat.pos_of_ne_zero (hs i hi)
  have hh := card_modular_residues_error N (∏ i ∈ P, s i) hm (crtResidueSet P s A)
    (filter_subset _ _)
  simp only [mod_mem_crtResidueSet_iff P s A hs, card_crtResidueSet P s A hs hpair hA] at hh
  exact hh

end LambertDigits.Digits.Foundation.Resonant
