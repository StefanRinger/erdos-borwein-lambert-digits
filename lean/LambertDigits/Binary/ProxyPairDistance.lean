import LambertDigits.Binary.ProxyDistantPairs

/-!
# Exact reduction of actual class collisions to short quotient gaps

Equal binary proxy heights force the source gap to be a multiple of t.
Every short pair is therefore injected into its quotient gap and earlier
source. The short source count may include later sources outside the
sampling interval; only an upper bound is asserted, so no boundary
remainder is needed. Long pairs retain the genuine far-pair estimate.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.ProxyPairDistance
open ProxyDistantPairs ProxyCollision LambertDigits.Collision

def classPairs (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    proxyHeight 1 t p.1 = proxyHeight 1 t p.2 ∧ P p.1 ∧ P p.2)

def nearClassPairs (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (K : ℕ) :
    Finset (ℕ × ℕ) :=
  (classPairs t P S).filter (fun p => p.2 - p.1 ≤ K)

def shortClassSources (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter (fun n => P n ∧ P (n + t * q) ∧
    proxyHeight 1 t (n + t * q) = proxyHeight 1 t n)

def shortClassCandidates (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (K : ℕ) :
    Finset (ℕ × ℕ) :=
  ((Icc 1 (K / t)) ×ˢ S).filter (fun p =>
    P p.2 ∧ P (p.2 + t * p.1) ∧
      proxyHeight 1 t (p.2 + t * p.1) = proxyHeight 1 t p.2)

/-- The original later source is recovered exactly from the quotient gap. -/
theorem collision_source_eq_quotient_gap {t p q : ℕ} (ht : 0 < t)
    (hpq : p < q) (heq : proxyHeight 1 t p = proxyHeight 1 t q) :
    q = p + t * ((q - p) / t) := by
  have hplus : p + (q - p) = q := Nat.add_sub_of_le hpq.le
  have hh : proxyHeight 1 t (p + (q - p)) = proxyHeight 1 t p := by
    rw [hplus]
    exact heq.symm
  have hd : t ∣ q - p := Int.natCast_dvd_natCast.mp
    ((binary_collision_iff_quotient ht).mp hh).1
  rw [Nat.mul_div_cancel' hd]
  exact hplus.symm

theorem shortClassCandidates_card (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (K : ℕ) :
    (shortClassCandidates t P S K).card =
      ∑ q ∈ Icc 1 (K / t), (shortClassSources t P S q).card := by
  simp only [shortClassCandidates, shortClassSources, card_filter, sum_product]

theorem nearClassPairs_card_le {t : ℕ} (ht : 0 < t) (P : ℕ → Prop)
    (S : Finset ℕ) (K : ℕ) :
    (nearClassPairs t P S K).card ≤
      ∑ q ∈ Icc 1 (K / t), (shortClassSources t P S q).card := by
  rw [← shortClassCandidates_card]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.2 - p.1) / t, p.1))
  · intro p hp
    obtain ⟨hpClass, hgap⟩ := mem_filter.mp hp
    obtain ⟨hpS, hpq, heq, hP, hP'⟩ := mem_filter.mp hpClass
    have hrec := collision_source_eq_quotient_gap ht hpq heq
    have hqpos : 1 ≤ (p.2 - p.1) / t := by
      by_contra hh
      have hz : (p.2 - p.1) / t = 0 := Nat.eq_zero_of_not_pos hh
      rw [hz, mul_zero, add_zero] at hrec
      omega
    have hqle : (p.2 - p.1) / t ≤ K / t := Nat.div_le_div_right hgap
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨mem_Icc.mpr ⟨hqpos, hqle⟩, (mem_product.mp hpS).1⟩
    · change P p.1 ∧ P (p.1 + t * ((p.2 - p.1) / t)) ∧
        proxyHeight 1 t (p.1 + t * ((p.2 - p.1) / t)) = proxyHeight 1 t p.1
      rw [← hrec]
      exact ⟨hP, hP', heq.symm⟩
  · intro p hp q hq hpq
    obtain ⟨hpClass, _⟩ := mem_filter.mp hp
    obtain ⟨hqClass, _⟩ := mem_filter.mp hq
    obtain ⟨_, hpord, hpheight, _, _⟩ := mem_filter.mp hpClass
    obtain ⟨_, hqord, hqheight, _, _⟩ := mem_filter.mp hqClass
    have hpRec := collision_source_eq_quotient_gap ht hpord hpheight
    have hqRec := collision_source_eq_quotient_gap ht hqord hqheight
    have hquot := congrArg Prod.fst hpq
    have hfirst := congrArg Prod.snd hpq
    apply Prod.ext hfirst
    exact hpRec.trans ((congrArg₂ (fun x y : ℕ => x + t * y) hfirst hquot).trans hqRec.symm)

/-- The finite combinatorial split keeps the genuine far pairs and drops
only the upper source restriction in the short part. -/
theorem classPairs_card_le_short_add_far {t : ℕ} (ht : 0 < t)
    (P : ℕ → Prop) (S : Finset ℕ) (K : ℕ) :
    (classPairs t P S).card ≤
      (∑ q ∈ Icc 1 (K / t), (shortClassSources t P S q).card) +
        (farPairs t S K).card := by
  have hcover : classPairs t P S ⊆ nearClassPairs t P S K ∪ farPairs t S K := by
    intro p hp
    by_cases hgap : p.2 - p.1 ≤ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hgap⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      constructor
      · obtain ⟨hpS, hpq, heq, _, _⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hpS, hpq, heq⟩
      · exact lt_of_not_ge hgap
  exact ((card_le_card hcover).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (nearClassPairs_card_le ht P S K) _)

def classCollisionMean (t : ℕ) (P : ℕ → Prop) (u : ℝ) : ℝ :=
  ((classPairs t P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u

def shortClassMean (t : ℕ) (P : ℕ → Prop) (X u : ℝ) : ℝ :=
  (∑ q ∈ Icc 1 (H X / t),
    ((shortClassSources t P (LambertDigits.Arithmetic.Model.sample u) q).card : ℝ)) / u

theorem classCollisionMean_le_short_add_far {t : ℕ} (ht : 0 < t)
    (P : ℕ → Prop) (X : ℝ) {u : ℝ} (hu : 0 < u) :
    classCollisionMean t P u ≤ shortClassMean t P X u + farMean t X u := by
  have hh : ((classPairs t P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) ≤
      (∑ q ∈ Icc 1 (H X / t),
        ((shortClassSources t P (LambertDigits.Arithmetic.Model.sample u) q).card : ℝ)) +
          ((farPairs t (LambertDigits.Arithmetic.Model.sample u) (H X)).card : ℝ) := by
    exact_mod_cast classPairs_card_le_short_add_far ht P (LambertDigits.Arithmetic.Model.sample u) (H X)
  simpa only [classCollisionMean, shortClassMean, farMean, add_div] using
    div_le_div_of_nonneg_right hh hu.le

#print axioms collision_source_eq_quotient_gap
#print axioms classPairs_card_le_short_add_far
#print axioms classCollisionMean_le_short_add_far

end LambertDigits.Binary.ProxyPairDistance
