import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Literal CRT averages for the rough sites of the paper

Finite averages for the rough sites.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Foundations.Entropy.Roughness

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

omit [DecidableEq ι] in
theorem mod_mem_crtResidueSet_iff (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0) (n : ℕ) :
    n % (∏ i ∈ P, s i) ∈ crtResidueSet P s A ↔ ∀ i ∈ P, n % s i ∈ A i := by
  have hm : 0 < ∏ i ∈ P, s i := prod_pos fun i hi => Nat.pos_of_ne_zero (hs i hi)
  simp only [crtResidueSet, mem_filter, mem_range, Nat.mod_lt n hm, true_and]
  constructor <;> intro h i hi
  · simpa only [Nat.mod_mod_of_dvd n (dvd_prod_of_mem s hi)] using h i hi
  · simpa only [Nat.mod_mod_of_dvd n (dvd_prod_of_mem s hi)] using h i hi

def negativeResidue (m j : ℕ) : ℕ := (m - j % m) % m

theorem negativeResidue_lt {m : ℕ} (hm : 0 < m) (j : ℕ) : negativeResidue m j < m :=
  Nat.mod_lt _ hm

theorem negativeResidue_add_modEq_zero {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Nat.ModEq m (negativeResidue m j + j) 0 := by
  have hj : j % m ≤ m := (Nat.mod_lt j hm).le
  have hsum : m - j % m + j % m = m := Nat.sub_add_cancel hj
  have h := (Nat.mod_modEq (m - j % m) m).add (Nat.mod_modEq j m).symm
  change Nat.ModEq m (negativeResidue m j + j) (m - j % m + j % m) at h
  rw [hsum] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem dvd_add_iff_mod_eq_negativeResidue {m : ℕ} (hm : 0 < m) (n j : ℕ) :
    m ∣ n + j ↔ n % m = negativeResidue m j := by
  have hroot := negativeResidue_add_modEq_zero hm j
  constructor
  · intro h
    have hc := Nat.ModEq.add_right_cancel' j ((Nat.modEq_zero_iff_dvd.mpr h).trans hroot.symm)
    exact hc.trans (Nat.mod_eq_of_lt (negativeResidue_lt hm j))
  · intro h
    have hc : Nat.ModEq m n (negativeResidue m j) := by
      change n % m = negativeResidue m j % m
      rwa [Nat.mod_eq_of_lt (negativeResidue_lt hm j)]
    exact Nat.modEq_zero_iff_dvd.mp ((hc.add_right j).trans hroot)

theorem negativeResidue_injective_on_range {m : ℕ} (hm : 0 < m) :
    Set.InjOn (negativeResidue m) (↑(range m) : Set ℕ) := by
  intro i hi j hj hij
  have hi0 := negativeResidue_add_modEq_zero hm i
  have hj0 := negativeResidue_add_modEq_zero hm j
  rw [hij] at hi0
  have hh := Nat.ModEq.add_left_cancel' (negativeResidue m j) (hi0.trans hj0.symm)
  exact hh.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

theorem range_modEq_card_of_dvd {Q m : ℕ} (hm : 0 < m) (hmQ : m ∣ Q) (a : ℕ) :
    ((range Q).filter (fun n => Nat.ModEq m n a)).card = Q/m := by
  have h := Nat.count_modEq_card Q hm a
  rw [Nat.count_eq_card_filter_range] at h
  simpa only [Nat.mod_eq_zero_of_dvd hmQ, Nat.not_lt_zero, if_false, Nat.add_zero] using h

theorem range_residueSet_card {Q m : ℕ} (hm : 0 < m) (hmQ : m ∣ Q)
    (A : Finset ℕ) (hA : A ⊆ range m) :
    ((range Q).filter (fun n => n % m ∈ A)).card = (Q/m)*A.card := by
  have hc := card_eq_sum_card_fiberwise
    (s := (range Q).filter (fun n => n % m ∈ A)) (t := A)
    (f := fun n => n % m) (fun n hn => (mem_filter.mp hn).2)
  rw [hc]
  have hf : ∀ a ∈ A, ((range Q).filter (fun n => n % m ∈ A)).filter
      (fun n => n % m = a) = (range Q).filter (fun n => Nat.ModEq m n a) := by
    intro a ha
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hA ha))]
    constructor
    · intro h
      exact ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,h.2 ▸ ha⟩,h.2⟩
  calc
    _ = ∑ _a ∈ A, Q/m := sum_congr rfl fun a ha => by
      rw [hf a ha,range_modEq_card_of_dvd hm hmQ]
    _ = _ := by simp [mul_comm]

theorem mean_range_residueSet {Q m : ℕ} (hQ : 0 < Q) (hm : 0 < m) (hmQ : m ∣ Q)
    (A : Finset ℕ) (hA : A ⊆ range m) :
    (∑ n ∈ range Q, if n % m ∈ A then (1 : ℝ) else 0)/(Q : ℝ) = A.card/(m : ℝ) := by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,range_residueSet_card hm hmQ A hA]
  rw [Nat.cast_mul,Nat.cast_div hmQ (by exact_mod_cast hm.ne')]
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp

theorem mean_range_crt_event {ι : Type*} [DecidableEq ι]
    {Q : ℕ} (hQ : 0 < Q) (P : Finset ι) (s : ι → ℕ) (A : ι → Finset ℕ)
    (hs : ∀ i ∈ P, s i ≠ 0)
    (hpair : Set.Pairwise (↑P : Set ι) (fun i j => Nat.Coprime (s i) (s j)))
    (hA : ∀ i ∈ P, A i ⊆ range (s i)) (hprod : (∏ i ∈ P, s i) ∣ Q) :
    (∑ n ∈ range Q, if ∀ i ∈ P, n % s i ∈ A i then (1 : ℝ) else 0)/(Q : ℝ) =
      ∏ i ∈ P, ((A i).card : ℝ)/(s i : ℝ) := by
  have hm : 0 < ∏ i ∈ P, s i := prod_pos fun i hi => Nat.pos_of_ne_zero (hs i hi)
  have h := mean_range_residueSet hQ hm hprod (crtResidueSet P s A) (filter_subset _ _)
  simp only [mod_mem_crtResidueSet_iff P s A hs,card_crtResidueSet P s A hs hpair hA] at h
  rw [Nat.cast_prod,Nat.cast_prod,← prod_div_distrib] at h
  exact h

def roughAt (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬p ∣ n

def roughShiftResidues (p : ℕ) (J : Finset ℕ) : Finset ℕ :=
  range p \ J.image (negativeResidue p)

theorem roughShiftResidues_condition {p : ℕ} (hp : 0 < p) (J : Finset ℕ) (n : ℕ) :
    n % p ∈ roughShiftResidues p J ↔ ∀ j ∈ J, ¬p ∣ n+j := by
  simp only [roughShiftResidues,mem_sdiff,mem_range,Nat.mod_lt n hp,true_and,mem_image]
  constructor
  · intro h j hj hd
    exact h ⟨j,hj,((dvd_add_iff_mod_eq_negativeResidue hp n j).mp hd).symm⟩
  · intro h hh
    obtain ⟨j,hj,he⟩ := hh
    exact h j hj ((dvd_add_iff_mod_eq_negativeResidue hp n j).mpr he.symm)

theorem roughShiftResidues_card {p : ℕ} (hp : 0 < p) (J : Finset ℕ) :
    (roughShiftResidues p J).card = p-(J.image (negativeResidue p)).card := by
  rw [roughShiftResidues,card_sdiff_of_subset,card_range]
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (negativeResidue_lt hp j)

theorem mean_range_rough_shifts {Q : ℕ} (hQ : 0 < Q) (P J : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) :
    (∑ n ∈ range Q, if ∀ j ∈ J, roughAt P (n+j) then (1 : ℝ) else 0)/(Q : ℝ) =
      ∏ p ∈ P, (1-((J.image (negativeResidue p)).card : ℝ)/(p : ℝ)) := by
  have hpair : Set.Pairwise (↑P : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  have h := mean_range_crt_event hQ P (fun p => p) (fun p => roughShiftResidues p J)
    (fun p hp => (hprime p hp).ne_zero) hpair (fun _ _ => sdiff_subset) hprod
  have he : ∀ n, (∀ p ∈ P, n % p ∈ roughShiftResidues p J) ↔ ∀ j ∈ J, roughAt P (n+j) := by
    intro n
    constructor
    · intro hh j hj p hp
      exact (roughShiftResidues_condition (hprime p hp).pos J n).mp (hh p hp) j hj
    · intro hh p hp
      exact (roughShiftResidues_condition (hprime p hp).pos J n).mpr fun j hj => hh j hj p hp
  simp_rw [he] at h
  rw [h]
  apply prod_congr rfl
  intro p hp
  have hcard : (J.image (negativeResidue p)).card ≤ p := by
    have hs : J.image (negativeResidue p) ⊆ range p := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (negativeResidue_lt (hprime p hp).pos j)
    simpa only [card_range] using card_le_card hs
  rw [roughShiftResidues_card (hprime p hp).pos,Nat.cast_sub hcard]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  field_simp

theorem mean_range_rough_shift {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (j : ℕ) :
    (∑ n ∈ range Q, if roughAt P (n+j) then (1 : ℝ) else 0)/(Q : ℝ) =
      ∏ p ∈ P, (1-1/(p : ℝ)) := by
  simpa using mean_range_rough_shifts hQ P {j} hprime hprod

theorem negativeResidue_eq_iff_modEq {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    negativeResidue p i = negativeResidue p j ↔ Nat.ModEq p i j := by
  constructor
  · intro h
    have hi := negativeResidue_add_modEq_zero hp i
    have hj := negativeResidue_add_modEq_zero hp j
    rw [h] at hi
    exact Nat.ModEq.add_left_cancel' (negativeResidue p j) (hi.trans hj.symm)
  · intro h
    change i % p = j % p at h
    simp only [negativeResidue,h]

theorem negativeResidue_pair_card {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (({i,j} : Finset ℕ).image (negativeResidue p)).card =
      if Nat.ModEq p i j then 1 else 2 := by
  by_cases h : Nat.ModEq p i j
  · simp [if_pos h,(negativeResidue_eq_iff_modEq hp i j).mpr h]
  · have hn : negativeResidue p i ≠ negativeResidue p j :=
      fun he => h ((negativeResidue_eq_iff_modEq hp i j).mp he)
    simp [if_neg h,hn]

theorem mean_range_rough_pair {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (i j : ℕ) :
    (∑ n ∈ range Q, if roughAt P (n+i) ∧ roughAt P (n+j) then (1 : ℝ) else 0)/(Q : ℝ) =
      ∏ p ∈ P, (1-(if Nat.ModEq p i j then (1 : ℝ) else 2)/(p : ℝ)) := by
  have hh := mean_range_rough_shifts hQ P {i,j} hprime hprod
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq] at hh
  rw [hh]
  apply prod_congr rfl
  intro p hp
  rw [negativeResidue_pair_card (hprime p hp).pos]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat]

def roughProgressionCount (P H : Finset ℕ) (stride n : ℕ) : ℕ :=
  (H.filter fun h => roughAt P (n+stride*h)).card

theorem roughProgressionCount_cast (P H : Finset ℕ) (stride n : ℕ) :
    (roughProgressionCount P H stride n : ℝ) =
      ∑ h ∈ H, if roughAt P (n+stride*h) then (1 : ℝ) else 0 := by
  simp only [roughProgressionCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- The mean of the literal finite progression count, for an arbitrary
finite set of indices and any stride. -/
theorem mean_roughProgressionCount {Q : ℕ} (hQ : 0 < Q) (P H : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (stride : ℕ) :
    (∑ n ∈ range Q, (roughProgressionCount P H stride n : ℝ))/(Q : ℝ) =
      (H.card : ℝ)*(∏ p ∈ P, (1-1/(p : ℝ))) := by
  simp_rw [roughProgressionCount_cast]
  rw [sum_comm,sum_div]
  simp_rw [mean_range_rough_shift hQ P hprime hprod]
  simp only [sum_const,nsmul_eq_mul]

/-- The exact second moment retains the dependence between two shifts.
The local factor has one forbidden residue precisely when their two
offsets agree modulo p, and otherwise has two forbidden residues. -/
theorem secondMoment_roughProgressionCount {Q : ℕ} (hQ : 0 < Q) (P H : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q) (stride : ℕ) :
    (∑ n ∈ range Q, (roughProgressionCount P H stride n : ℝ)^2)/(Q : ℝ) =
      ∑ i ∈ H, ∑ j ∈ H,
        ∏ p ∈ P, (1-(if Nat.ModEq p (stride*i) (stride*j) then (1 : ℝ) else 2)/(p : ℝ)) := by
  have he (n i j : ℕ) :
      (if roughAt P (n+stride*i) then (1 : ℝ) else 0)*
        (if roughAt P (n+stride*j) then (1 : ℝ) else 0) =
      if roughAt P (n+stride*i) ∧ roughAt P (n+stride*j) then 1 else 0 := by
    split_ifs <;> simp_all
  simp_rw [roughProgressionCount_cast,pow_two,sum_mul_sum,he]
  rw [sum_comm (s := range Q) (t := H)]
  simp_rw [sum_comm (s := range Q) (t := H)]
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  exact mean_range_rough_pair hQ P hprime hprod (stride*i) (stride*j)

#print axioms mean_range_rough_shift
#print axioms mean_range_rough_pair
#print axioms mean_roughProgressionCount
#print axioms secondMoment_roughProgressionCount

end LambertDigits.Foundations.Entropy.Roughness
