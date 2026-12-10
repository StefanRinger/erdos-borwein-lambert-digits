import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairWindows
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Actual crossing pairs at a dyadic prefix cut -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PairIntersection

def prefixPairs (P : ℕ → ℕ → Prop) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 N)).filter (fun z => P z.1 z.2)

def interval (P : ℕ → ℕ → Prop) (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc A B).product (Ioc A B)).filter (fun z => P z.1 z.2)

def crossing (P : ℕ → ℕ → Prop) (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 A).product (Ioc A B)).filter (fun z => P z.1 z.2)

theorem prefix_mono (P : ℕ → ℕ → Prop) {A B : ℕ} (h : A ≤ B) :
    prefixPairs P A ⊆ prefixPairs P B := by
  rintro ⟨n, m⟩ hz
  obtain ⟨hmem, hp⟩ := mem_filter.mp hz
  obtain ⟨hn, hm⟩ := mem_product.mp hmem
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans h⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans h⟩⟩, hp⟩

theorem partition (P : ℕ → ℕ → Prop) (hP : ∀ n m, P n m → n < m)
    {A B : ℕ} (hAB : A ≤ B) :
    prefixPairs P B = prefixPairs P A ∪ (interval P A B ∪ crossing P A B) := by
  ext z
  rcases z with ⟨n, m⟩
  simp only [prefixPairs, interval, crossing, product_eq_sprod,
    mem_filter, mem_product, mem_Icc, mem_Ioc, mem_union]
  constructor
  · rintro ⟨⟨⟨hn, hnB⟩, ⟨hm, hmB⟩⟩, hp⟩
    have ho := hP n m hp
    by_cases hmA : m ≤ A
    · exact Or.inl ⟨⟨⟨hn, by omega⟩, ⟨hm, hmA⟩⟩, hp⟩
    · by_cases hnA : n ≤ A
      · exact Or.inr (Or.inr ⟨⟨⟨hn, hnA⟩, ⟨by omega, hmB⟩⟩, hp⟩)
      · exact Or.inr (Or.inl ⟨⟨⟨by omega, hnB⟩, ⟨by omega, hmB⟩⟩, hp⟩)
  · rintro (⟨⟨⟨hn, hnA⟩, ⟨hm, hmA⟩⟩, hp⟩ | h)
    · exact ⟨⟨⟨hn, hnA.trans hAB⟩, ⟨hm, hmA.trans hAB⟩⟩, hp⟩
    · rcases h with ⟨⟨⟨hn, hnB⟩, ⟨hm, hmB⟩⟩, hp⟩ | ⟨⟨⟨hn, hnA⟩, ⟨hm, hmB⟩⟩, hp⟩
      · exact ⟨⟨⟨by omega, hnB⟩, ⟨by omega, hmB⟩⟩, hp⟩
      · exact ⟨⟨⟨hn, hnA.trans hAB⟩, ⟨by omega, hmB⟩⟩, hp⟩

theorem card_partition (P : ℕ → ℕ → Prop) (hP : ∀ n m, P n m → n < m)
    {A B : ℕ} (hAB : A ≤ B) :
    (prefixPairs P B).card = (prefixPairs P A).card + (interval P A B).card + (crossing P A B).card := by
  have hdis : Disjoint (interval P A B) (crossing P A B) := by
    apply disjoint_left.mpr
    intro z hz hw
    have hn := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
    have hn' := (mem_Icc.mp (mem_product.mp (mem_filter.mp hw).1).1).2
    omega
  have hdis' : Disjoint (prefixPairs P A) (interval P A B ∪ crossing P A B) := by
    apply disjoint_left.mpr
    intro z hz hw
    have hm := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).2
    rcases mem_union.mp hw with hw | hw
    · have hm' := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hw).1).2).1
      omega
    · have hm' := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hw).1).2).1
      omega
  rw [partition P hP hAB, card_union_of_disjoint hdis', card_union_of_disjoint hdis]
  omega

theorem crossing_le_square (P : ℕ → ℕ → Prop) (A B K : ℕ)
    (hgap : ∀ n m, 1 ≤ n → n ≤ A → A < m → m ≤ B → P n m → m ≤ n + K) :
    (crossing P A B).card ≤ K ^ 2 := by
  have hsub : crossing P A B ⊆ (Ioc (A - K) A).product (Ioc A (A + K)) := by
    intro z hz
    obtain ⟨hmem, hp⟩ := mem_filter.mp hz
    obtain ⟨hn, hm⟩ := mem_product.mp hmem
    obtain ⟨hn0, hnA⟩ := mem_Icc.mp hn
    obtain ⟨hmA, hmB⟩ := mem_Ioc.mp hm
    have hg := hgap z.1 z.2 hn0 hnA hmA hmB hp
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega, hnA⟩,
      mem_Ioc.mpr ⟨hmA, by omega⟩⟩
  have hc := card_le_card hsub
  have he : ((Ioc (A - K) A).product (Ioc A (A + K))).card =
      (Ioc (A - K) A).card * (Ioc A (A + K)).card := Finset.card_product _ _
  rw [he, Nat.card_Ioc, Nat.card_Ioc] at hc
  have hb : A - (A - K) ≤ K := by omega
  exact hc.trans (by simpa only [Nat.add_sub_cancel_left, pow_two] using Nat.mul_le_mul_right K hb)

end LambertDigits.NumberFields.Binary.Law.PairIntersection

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

def crossingPairs (r R γ : ℕ) (Y : ℝ) : ℕ :=
  (PairIntersection.crossing (d.IsClassPair r R γ) ⌊Y⌋₊ ⌊2 * Y⌋₊).card

theorem cumulativePairs_mono (r R γ : ℕ) : Monotone (d.cumulativePairs r R γ) := by
  intro X Y hXY
  exact card_le_card (PairIntersection.prefix_mono _ (Nat.floor_mono hXY))

theorem cumulativePairs_split (r R γ : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    d.cumulativePairs r R γ (2 * Y) = d.cumulativePairs r R γ Y +
      d.collisionCount r R γ Y + d.crossingPairs r R γ Y :=
  PairIntersection.card_partition _ (fun n m hp => hp.1) (Nat.floor_mono (by linarith))

theorem crossingPairs_le (r R γ C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) (Y : ℝ) :
    d.crossingPairs r R γ Y ≤ (d.initialExponent + C * Nat.log 2 ⌊2 * Y⌋₊) ^ 2 := by
  apply PairIntersection.crossing_le_square
  intro n m hn hnA hmA hmB hp
  have hE := (d.exponent_le_natLog hC (by omega : m ≠ 0)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.log_mono_right hmB)) _)
  have heq := hp.2.2.2.2.2
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hmnZ : (0 : ℤ) ≤ (m : ℤ) - n := by omega
  have hmulg := le_mul_of_one_le_left hmnZ hrZ
  have hEZ : (d.exponent m : ℤ) ≤ d.initialExponent + C * Nat.log 2 ⌊2 * Y⌋₊ := by exact_mod_cast hE
  have hEn : (0 : ℤ) ≤ d.exponent n := by positivity
  have hbound : (m : ℤ) ≤ n + (d.initialExponent + C * Nat.log 2 ⌊2 * Y⌋₊ : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hbound

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
