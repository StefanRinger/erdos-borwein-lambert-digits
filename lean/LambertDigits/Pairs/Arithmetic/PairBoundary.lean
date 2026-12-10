import LambertDigits.Pairs.Logarithmic.Counting

/-! # Exact cumulative, dyadic and crossing counts for one genuine pair relation -/

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Every ordered
source pair is counted once by the smaller first source.
-/
def relationPairs (R : ℕ → ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def relationPrefix (R : ℕ → ℕ → Prop) (x : ℝ) : ℕ :=
  (relationPairs R (Icc 1 ⌊x⌋₊)).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def relationWindow (R : ℕ → ℕ → Prop) (u : ℝ) : ℕ :=
  (relationPairs R (Ioc ⌊u⌋₊ ⌊2*u⌋₊)).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def relationCrossing (R : ℕ → ℕ → Prop) (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 a) ×ˢ (Ioc a b)).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The genuine
three-way partition retains every crossing pair with its correct sign.
-/
theorem relationPairDecomposition (R : ℕ → ℕ → Prop) {a b : ℕ} (hab : a ≤ b) :
    (relationPairs R (Icc 1 b)).card = (relationPairs R (Icc 1 a)).card +
      (relationPairs R (Ioc a b)).card + (relationCrossing R a b).card := by
  have hsets : relationPairs R (Icc 1 b) =
      (relationPairs R (Icc 1 a) ∪ relationPairs R (Ioc a b)) ∪
        relationCrossing R a b := by
    ext p
    simp only [relationPairs, relationCrossing, mem_union, mem_filter,
      mem_product, mem_Icc, mem_Ioc]
    by_cases hrel : R p.1 p.2 <;> simp only [hrel, and_true, and_false,
      false_or, or_false] <;> omega
  have hd₁ : Disjoint (relationPairs R (Icc 1 a)) (relationPairs R (Ioc a b)) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [relationPairs, mem_filter, mem_product, mem_Icc, mem_Ioc] at hp hq
    omega
  have hd₂ : Disjoint (relationPairs R (Icc 1 a) ∪ relationPairs R (Ioc a b))
      (relationCrossing R a b) := by
    apply disjoint_left.mpr
    intro p hp hq
    rcases mem_union.mp hp with hp | hp
    · simp only [relationPairs, relationCrossing, mem_filter,
        mem_product, mem_Icc, mem_Ioc] at hp hq
      omega
    · simp only [relationPairs, relationCrossing, mem_filter,
        mem_product, mem_Icc, mem_Ioc] at hp hq
      omega
  rw [hsets, card_union_of_disjoint hd₂, card_union_of_disjoint hd₁]

/-- Paper: cor:res-natural-conditional (Corollary 3.10). A proved
source displacement bound places the actual crossing pairs in a square.
-/
theorem relationCrossingBound (R : ℕ → ℕ → Prop) (a b L : ℕ)
    (hgap : ∀ n m : ℕ, 1 ≤ n → n ≤ a → a < m → m ≤ b →
      n < m → R n m → m ≤ n + L) :
    (relationCrossing R a b).card ≤ L^2 := by
  have hs : relationCrossing R a b ⊆ (Ioc (a-L) a) ×ˢ (Ioc a (a+L)) := by
    intro p hp
    obtain ⟨hmem, hnm, hrel⟩ := mem_filter.mp hp
    obtain ⟨hn,hm⟩ := mem_product.mp hmem
    obtain ⟨hn1,hna⟩ := mem_Icc.mp hn
    obtain ⟨ham,hmb⟩ := mem_Ioc.mp hm
    have hg := hgap p.1 p.2 hn1 hna ham hmb hnm hrel
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,hna⟩,
      mem_Ioc.mpr ⟨ham,by omega⟩⟩
  have hl : (Ioc (a-L) a).card ≤ L := by simp only [Nat.card_Ioc]; omega
  calc
    (relationCrossing R a b).card ≤ ((Ioc (a-L) a) ×ˢ (Ioc a (a+L))).card :=
      card_le_card hs
    _ = (Ioc (a-L) a).card * L := by simp
    _ ≤ L*L := Nat.mul_le_mul_right L hl
    _ = L^2 := by ring

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The exact
cumulative increment at every nonnegative real dyadic scale.
-/
theorem relationDyadicDecomposition (R : ℕ → ℕ → Prop) {u : ℝ} (hu : 0 ≤ u) :
    relationPrefix R (2*u) = relationPrefix R u + relationWindow R u +
      (relationCrossing R ⌊u⌋₊ ⌊2*u⌋₊).card :=
  relationPairDecomposition R (Nat.floor_mono (by linarith : u ≤ 2*u))

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The cumulative
count is monotone without an upper second-moment hypothesis.
-/
theorem relationPrefixMonotone (R : ℕ → ℕ → Prop) : Monotone (relationPrefix R) := by
  intro x y hxy
  apply card_le_card
  intro p hp
  obtain ⟨hs,hpair⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨?_,hpair⟩
  apply mem_product.mpr
  obtain ⟨hn,hm⟩ := mem_product.mp hs
  exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩,
    mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (Nat.floor_mono hxy)⟩⟩

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.relationPairDecomposition
#print axioms LambertDigits.Pairs.Arithmetic.relationCrossingBound
#print axioms LambertDigits.Pairs.Arithmetic.relationDyadicDecomposition
