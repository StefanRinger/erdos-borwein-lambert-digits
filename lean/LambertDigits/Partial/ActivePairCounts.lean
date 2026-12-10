

import LambertDigits.Partial.ActiveLowProxy
import LambertDigits.Binary.ProxyDistantPairs

/-!
# Finite pair decomposition for the partially active proxy height

The heights are integers. The source gaps in a collision are multiples
of t; distant pairs are charged through the unchanged full omega
moment estimate.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem activeOmega_le_omega (n : ℕ) : d.activeOmega n ≤ LambertDigits.Arithmetic.Model.omega n := by
  rw [LambertDigits.Arithmetic.Model.array_omega_eq_card]
  exact card_filter_le _ _

def activeClassesPairs (P : ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    d.activeProxyHeight 1 p.1 = d.activeProxyHeight 1 p.2 ∧ P p.1 ∧ P p.2)

def activeFarPairs (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    d.activeProxyHeight 1 p.1 = d.activeProxyHeight 1 p.2 ∧ K < p.2 - p.1)

def activeShortSources (P : ℕ → Prop) (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter (fun n => P n ∧ P (n + t * q) ∧
    d.activeProxyHeight 1 (n + t * q) = d.activeProxyHeight 1 n)

theorem active_collision_gap_le {p q : ℕ}
    (heq : d.activeProxyHeight 1 p = d.activeProxyHeight 1 q) :
    q ≤ p + t * LambertDigits.Arithmetic.Model.omega q := by
  have hω := d.activeOmega_le_omega q
  have hp : (0 : ℤ) ≤ (t : ℤ) * d.activeOmega p := by positivity
  have hωI : (t : ℤ) * d.activeOmega q ≤ (t : ℤ) * LambertDigits.Arithmetic.Model.omega q := by
    exact_mod_cast Nat.mul_le_mul_left t hω
  simp only [activeProxyHeight, Nat.cast_one, one_mul] at heq
  have hh : (q : ℤ) ≤ (p : ℤ) + (t : ℤ) * LambertDigits.Arithmetic.Model.omega q := by omega
  exact_mod_cast hh

theorem active_collision_quotient_gap {p q : ℕ} (hpq : p < q)
    (heq : d.activeProxyHeight 1 p = d.activeProxyHeight 1 q) :
    q = p + t * ((q - p) / t) := by
  have hdiv : (t : ℤ) ∣ ((q - p : ℕ) : ℤ) := by
    refine ⟨(d.activeOmega q : ℤ) - d.activeOmega p, ?_⟩
    simp only [activeProxyHeight, Nat.cast_one, one_mul] at heq
    rw [Int.natCast_sub hpq.le]
    nlinarith
  have hd : t ∣ q - p := Int.natCast_dvd_natCast.mp hdiv
  rw [Nat.mul_div_cancel' hd]
  omega

theorem active_collision_mul_gap_iff (n q : ℕ) :
    d.activeProxyHeight 1 (n + t * q) = d.activeProxyHeight 1 n ↔
      (d.activeOmega (n + t * q) : ℤ) - d.activeOmega n = q := by
  have ht : (t : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt d.one_le_t)
  simp only [activeProxyHeight, Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul]
  constructor
  · intro h
    have he : (t : ℤ) * ((d.activeOmega (n + t * q) : ℤ) - d.activeOmega n - q) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht)
  · intro h
    nlinarith

theorem active_classes_pairs_short_far (P : ℕ → Prop) (S : Finset ℕ) (K : ℕ) :
    (d.activeClassesPairs P S).card ≤
      (∑ q ∈ Icc 1 (K / t), (d.activeShortSources P S q).card) +
        (d.activeFarPairs S K).card := by
  let near := (d.activeClassesPairs P S).filter (fun p => p.2 - p.1 ≤ K)
  let candidates := ((Icc 1 (K / t)) ×ˢ S).filter (fun p =>
    P p.2 ∧ P (p.2 + t * p.1) ∧
      d.activeProxyHeight 1 (p.2 + t * p.1) = d.activeProxyHeight 1 p.2)
  have hc : candidates.card = ∑ q ∈ Icc 1 (K / t), (d.activeShortSources P S q).card := by
    simp only [candidates, activeShortSources, card_filter, sum_product]
  have hn : near.card ≤ candidates.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.2 - p.1) / t, p.1))
    · intro p hp
      obtain ⟨hclass, hgap⟩ := mem_filter.mp hp
      obtain ⟨hpS, hpq, heq, hP, hP'⟩ := mem_filter.mp hclass
      have hrec := d.active_collision_quotient_gap hpq heq
      have hqpos : 1 ≤ (p.2 - p.1) / t := by
        by_contra hh
        have hz : (p.2 - p.1) / t = 0 := Nat.eq_zero_of_not_pos hh
        rw [hz, mul_zero, add_zero] at hrec
        omega
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr
        ⟨hqpos, Nat.div_le_div_right hgap⟩, (mem_product.mp hpS).1⟩, ?_⟩
      change P p.1 ∧ P (p.1 + t * ((p.2 - p.1) / t)) ∧ _
      rw [← hrec]
      exact ⟨hP, hP', heq.symm⟩
    · intro p hp q hq hpq
      obtain ⟨hpc, _⟩ := mem_filter.mp hp
      obtain ⟨hqc, _⟩ := mem_filter.mp hq
      obtain ⟨_, hpord, hpheight, _, _⟩ := mem_filter.mp hpc
      obtain ⟨_, hqord, hqheight, _, _⟩ := mem_filter.mp hqc
      have hpRec := d.active_collision_quotient_gap hpord hpheight
      have hqRec := d.active_collision_quotient_gap hqord hqheight
      have hquot := congrArg Prod.fst hpq
      have hfirst := congrArg Prod.snd hpq
      exact Prod.ext hfirst (hpRec.trans
        ((congrArg₂ (fun x y : ℕ => x + t * y) hfirst hquot).trans hqRec.symm))
  have hcover : d.activeClassesPairs P S ⊆ near ∪ d.activeFarPairs S K := by
    intro p hp
    by_cases hgap : p.2 - p.1 ≤ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hgap⟩)
    · obtain ⟨hpS, hpq, heq, _, _⟩ := mem_filter.mp hp
      exact mem_union_right _ (mem_filter.mpr ⟨hpS, hpq, heq, lt_of_not_ge hgap⟩)
  rw [hc] at hn
  exact ((card_le_card hcover).trans (card_union_le _ _)).trans (Nat.add_le_add_right hn _)

theorem active_early_partner_card_le (S : Finset ℕ) (N q : ℕ)
    (hq : 1 ≤ q) (hqN : q ≤ N) :
    (S.filter fun p => p < q ∧ d.activeProxyHeight 1 p = d.activeProxyHeight 1 q).card ≤
      t * Nat.log 2 N := by
  have hsub : (S.filter fun p => p < q ∧
      d.activeProxyHeight 1 p = d.activeProxyHeight 1 q) ⊆
      Ico (q - t * Nat.log 2 N) q := by
    intro p hp
    obtain ⟨_, hpq, heq⟩ := mem_filter.mp hp
    have hd := d.active_collision_gap_le heq
    have hω := Nat.mul_le_mul_left t
      ((omega_le_natLog (by omega : q ≠ 0)).trans (Nat.log_mono_right hqN))
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

theorem active_far_pairs_card_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (d.activeFarPairs S K).card ≤
      ((S.filter fun n => K / t < OmegaIn Set.univ n).card) * (t * Nat.log 2 N) := by
  have he : (d.activeFarPairs S K).card = ∑ q ∈ S,
      (S.filter fun p => p < q ∧ d.activeProxyHeight 1 p = d.activeProxyHeight 1 q ∧
        K < q - p).card := by
    simp only [activeFarPairs, card_filter, sum_product]
    rw [sum_comm]
  rw [he]
  calc
    _ ≤ ∑ q ∈ S, if K / t < OmegaIn Set.univ q then t * Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases hbad : K / t < OmegaIn Set.univ q
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (d.active_early_partner_card_le S N q (hS q hq).1 (hS q hq).2)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        have hh := (mem_filter.mp hp).2
        have hgap := d.active_collision_gap_le hh.2.1
        have hΩ := Nat.mul_le_mul_left t (omega_le_OmegaIn_univ q)
        have hsmall := Nat.mul_le_mul_left t (Nat.le_of_not_gt hbad)
        have hdiv := Nat.mul_div_le K t
        omega
    _ = _ := by simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

theorem active_far_pairs_moment_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((d.activeFarPairs S K).card : ℝ) ≤
      (t : ℝ) * (Nat.log 2 N : ℝ) * z ^ (-((K / t : ℕ) : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((d.activeFarPairs S K).card : ℝ) ≤
      ((S.filter fun n => K / t < OmegaIn Set.univ n).card : ℝ) *
        ((t : ℝ) * (Nat.log 2 N : ℝ)) := by
    exact_mod_cast d.active_far_pairs_card_le S N K hS
  have htail := mul_le_mul_of_nonneg_right
    (omega_exception_card_le S N (K / t) hS hz1 hz2)
    (mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg (Nat.log 2 N)))
  exact hcard.trans (by convert htail using 1 <;> ring)

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_classes_pairs_short_far
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_far_pairs_moment_le
