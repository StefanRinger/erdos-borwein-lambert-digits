import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairFibers
import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds
import LambertDigits.NumberFields.Binary.Law.ResonancePrimeParts
import LambertDigits.Additive.Model.TameSourceWidth

/-! # Original source-window means for the actual physical height -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PairTransfer

def intervalPairs (height : ℕ → ℤ) (P : ℕ → Prop) (a b : ℕ) : ℕ :=
  (orderedPairs height P (Ioc a b)).card

theorem intervalPairs_extend (height : ℕ → ℤ) (P : ℕ → Prop) (a b B V : ℕ)
    (hV : ∀ q ∈ Ioc b (b + B),
      ((Ioc a (b + B)).filter (fun p => p < q ∧ height p = height q ∧ P p ∧ P q)).card ≤ V) :
    intervalPairs height P a (b + B) ≤ intervalPairs height P a b + B * V := by
  let T := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    (fun p => p.1 < p.2 ∧ height p.1 = height p.2 ∧ P p.1 ∧ P p.2)
  have hsub : orderedPairs height P (Ioc a (b + B)) ⊆ orderedPairs height P (Ioc a b) ∪ T := by
    intro p hp
    obtain ⟨hm, hlt, heq, hP, hP'⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hm
    by_cases hb : p.2 ≤ b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h₁).1, hlt.le.trans hb⟩,
          mem_Ioc.mpr ⟨(mem_Ioc.mp h₂).1, hb⟩⟩, hlt, heq, hP, hP'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨h₁, mem_Ioc.mpr ⟨Nat.lt_of_not_ge hb, (mem_Ioc.mp h₂).2⟩⟩,
        hlt, heq, hP, hP'⟩)
  have hT : T.card ≤ B * V := by
    have he : T.card = ∑ q ∈ Ioc b (b + B),
        ((Ioc a (b + B)).filter (fun p => p < q ∧ height p = height q ∧ P p ∧ P q)).card := by
      simp only [T, card_filter, sum_product]
      rw [sum_comm]
    rw [he]
    exact (sum_le_sum hV).trans_eq (by simp)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))

theorem window_pair_mean_le (height : ℕ → ℤ) (P : ℕ → Prop)
    (S : Finset ℕ) (position : ℕ → ℕ) (weight : ℕ → ℝ)
    (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * intervalPairs height P (position n) (position n + L)) ≤
      (L : ℝ) * β * intervalPairs height P a b := by
  apply pair_window_mean_le S (orderedPairs height P (Ioc a b))
    position weight _ L β hβ hw (fun p hp => (mem_filter.mp hp).2.1) hatom
  intro n hn
  unfold intervalPairs
  apply card_le_card
  intro p hp
  obtain ⟨hm, hlt, heq, hP, hP'⟩ := mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := mem_product.mp hm
  have hi₁ := mem_Ioc.mp h₁
  have hi₂ := mem_Ioc.mp h₂
  have hb := hwindow n hn
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hb.1 hi₁.1, hi₁.2.trans hb.2⟩,
      mem_Ioc.mpr ⟨lt_of_le_of_lt hb.1 hi₂.1, hi₂.2.trans hb.2⟩⟩,
    hlt, heq, hP, hP'⟩, hi₁.1, hi₂.2⟩

end LambertDigits.NumberFields.Binary.Law.PairTransfer

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PairTransfer LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem exponent_le_natLog {C n : ℕ} (hC : d.C ≤ (C : ℝ)) (hn : n ≠ 0) :
    d.exponent n ≤ d.initialExponent + C * Nat.log 2 n := by
  have hh := d.exponent_div_le_nat hn (one_dvd n) hC
  simp only [Nat.div_one] at hh
  exact hh.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left C (LambertDigits.Additive.Model.cardFactors_le_natLog hn)) _)

theorem physical_earlier_partners_le {r C : ℕ} (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (P : ℕ → Prop) (S : Finset ℕ) (U q : ℕ) (hq : 1 ≤ q) (hqU : q ≤ U) :
    (S.filter (fun p => p < q ∧ physicalHeight d r p = physicalHeight d r q ∧ P p ∧ P q)).card ≤
      d.initialExponent + C * Nat.log 2 U := by
  have hE := (d.exponent_le_natLog hC (by omega : q ≠ 0)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.log_mono_right hqU)) _)
  have hsub : (S.filter (fun p => p < q ∧ physicalHeight d r p = physicalHeight d r q ∧ P p ∧ P q)) ⊆
      Ico (q - (d.initialExponent + C * Nat.log 2 U)) q := by
    intro p hp
    obtain ⟨_, hpq, heq, _, _⟩ := mem_filter.mp hp
    have hrI : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have hpqI : (p : ℤ) ≤ q := by exact_mod_cast hpq.le
    have hstep := le_mul_of_one_le_left (sub_nonneg.mpr hpqI) hrI
    unfold physicalHeight at heq
    have hEpos : (0 : ℤ) ≤ d.exponent p := by positivity
    have hgap : q ≤ p + d.exponent q := by
      have hh : (q : ℤ) ≤ p + d.exponent q := by nlinarith
      exact_mod_cast hh
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

theorem physical_intervalPairs_extend {r C : ℕ} (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (P : ℕ → Prop) (a b B : ℕ) :
    intervalPairs (physicalHeight d r) P a (b + B) ≤
      intervalPairs (physicalHeight d r) P a b +
        B * (d.initialExponent + C * Nat.log 2 (b + B)) := by
  apply intervalPairs_extend
  intro q hq
  exact d.physical_earlier_partners_le hr hC P (Ioc a (b + B)) (b + B) q
    (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2

def physicalCollision (r : ℕ) (P : ℕ → Prop) (u : ℝ) : ℝ :=
  (intervalPairs (physicalHeight d r) P ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) / u

def physicalBoundary (C : ℕ) (u : ℝ) (L : ℕ) : ℝ :=
  ((L + 1 : ℕ) : ℝ) *
    (d.initialExponent + (C : ℝ) * Nat.log 2 (⌊2 * u⌋₊ + (L + 1))) / u

theorem physical_probe_windows_le {r C : ℕ} (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (P : ℕ → Prop) {N : ℝ} {Q v : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hv : 0 < v) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      intervalPairs (physicalHeight d r) P (coverIndex v n) (coverIndex v n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (d.physicalCollision r P (N / v) + d.physicalBoundary C (N / v) L) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hs := window_pair_mean_le (physicalHeight d r) P (sample N) (coverIndex v)
    (pointMass N Q) L ⌊N / v⌋₊ (⌊2 * (N / v)⌋₊ + (L + 1))
    (v * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hv hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hv)
  have hb : (intervalPairs (physicalHeight d r) P ⌊N / v⌋₊
      (⌊2 * (N / v)⌋₊ + (L + 1)) : ℝ) ≤
      intervalPairs (physicalHeight d r) P ⌊N / v⌋₊ ⌊2 * (N / v)⌋₊ +
        ((L + 1 : ℕ) : ℝ) *
          (d.initialExponent + (C : ℝ) * Nat.log 2 (⌊2 * (N / v)⌋₊ + (L + 1))) := by
    exact_mod_cast d.physical_intervalPairs_extend hr hC P ⌊N / v⌋₊ ⌊2 * (N / v)⌋₊ (L + 1)
  refine hs.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  unfold physicalCollision physicalBoundary
  field_simp

theorem physicalBoundary_le_old {C L : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hlog : 1 ≤ Nat.log 2 (⌊2 * u⌋₊ + (L + 1))) :
    d.physicalBoundary C u L ≤
      (d.initialExponent + (C : ℝ)) * collisionBoundary u L := by
  have hlogR : (1 : ℝ) ≤ Nat.log 2 (⌊2 * u⌋₊ + (L + 1)) := by exact_mod_cast hlog
  have hA : (d.initialExponent : ℝ) ≤
      d.initialExponent * (Nat.log 2 (⌊2 * u⌋₊ + (L + 1)) : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hlogR
  unfold physicalBoundary collisionBoundary
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hA
      ((C : ℝ) * Nat.log 2 (⌊2 * u⌋₊ + (L + 1)))) (Nat.cast_nonneg (L + 1))) hu
  calc
    _ = ((L + 1 : ℕ) : ℝ) *
        ((C : ℝ) * Nat.log 2 (⌊2 * u⌋₊ + (L + 1)) + d.initialExponent) / u := by ring
    _ ≤ _ := hh
    _ = _ := by ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
