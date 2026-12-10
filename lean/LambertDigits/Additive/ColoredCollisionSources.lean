import LambertDigits.Arithmetic.Model.CollisionTransfer
import LambertDigits.Additive.Model.Definitions

/-! # Exact ordered source pairs and their actual window reads -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), literal ordered distinct source pairs on an arbitrary finite source set. -/
def orderedSourcePairs (w : ℕ → ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.offDiag.filter (fun pq => shift w pq.1 = shift w pq.2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), enlarging the genuine source set can only add ordered collisions. -/
theorem orderedSourcePairsMonotone (w : ℕ → ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    orderedSourcePairs w S ⊆ orderedSourcePairs w T := by
  intro pq hpq
  obtain ⟨hpq,heq⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hST hp,hST hq,hne⟩,heq⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the prefix statistic is exactly the manuscript's ordered pair count G_w. -/
theorem orderedSourcePairsPrefixEq (w : ℕ → ℕ) (N : ℕ) :
    (orderedSourcePairs w (Icc 1 N)).card = G w N := by
  unfold orderedSourcePairs G
  congr 1
  ext pq
  simp only [mem_filter,mem_offDiag,mem_product]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), pairs with both sources in a new interval inject into the literal cumulative pair increment. -/
theorem orderedSourcePairsIntervalAddPrefixLe (w : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (orderedSourcePairs w (Ioc a b)).card + G w a ≤ G w b := by
  have hdis : Disjoint (orderedSourcePairs w (Ioc a b)) (orderedSourcePairs w (Icc 1 a)) := by
    apply disjoint_left.mpr
    intro pq hp hq
    have hp' := (mem_offDiag.mp (mem_filter.mp hp).1).1
    have hq' := (mem_offDiag.mp (mem_filter.mp hq).1).1
    have := (mem_Ioc.mp hp').1
    have := (mem_Icc.mp hq').2
    omega
  have hs : orderedSourcePairs w (Ioc a b) ∪ orderedSourcePairs w (Icc 1 a) ⊆
      orderedSourcePairs w (Icc 1 b) := by
    apply union_subset
    · apply orderedSourcePairsMonotone
      intro n hn
      exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
    · apply orderedSourcePairsMonotone
      intro n hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hab⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hdis,orderedSourcePairsPrefixEq,orderedSourcePairsPrefixEq] at h
  exact h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), any ordered pair is read at at most L positions under a genuine source-position atom bound. -/
theorem orderedPairReadMassLe (S : Finset ℕ) (position : ℕ → ℕ) (weight : ℕ → ℝ)
    (L p q : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * if p ∈ Ioc (position n) (position n+L) ∧
      q ∈ Ioc (position n) (position n+L) then 1 else 0) ≤ (L : ℝ)*β := by
  let T := Ico (p-L) p
  have hread : (S.filter fun n => p ∈ Ioc (position n) (position n+L) ∧
      q ∈ Ioc (position n) (position n+L)) ⊆ S.filter (fun n => position n ∈ T) := by
    intro n hn
    obtain ⟨hnS,hp,_⟩ := mem_filter.mp hn
    have hh := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨hnS,mem_Ico.mpr ⟨by omega,hh.1⟩⟩
  calc
    _ = ∑ n ∈ S with p ∈ Ioc (position n) (position n+L) ∧
        q ∈ Ioc (position n) (position n+L), weight n := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ ≤ ∑ n ∈ S with position n ∈ T, weight n :=
      sum_le_sum_of_subset_of_nonneg hread (fun n hn _ => hw n (mem_filter.mp hn).1)
    _ = ∑ m ∈ T, ∑ n ∈ S with position n = m, weight n :=
      (sum_fiberwise_eq_sum_filter S T position weight).symm
    _ ≤ ∑ _m ∈ T, β := sum_le_sum (fun m _ => hatom m)
    _ = (T.card : ℝ)*β := by simp
    _ ≤ (L : ℝ)*β := by
      apply mul_le_mul_of_nonneg_right _ hβ
      have hc : T.card ≤ L := by simp only [T,Nat.card_Ico]; omega
      exact_mod_cast hc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact finite Fubini transfers actual window collisions to source pairs in a containing interval. -/
theorem orderedWindowPairMeanLe (w : ℕ → ℕ) (S : Finset ℕ) (position : ℕ → ℕ)
    (weight : ℕ → ℝ) (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n+L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n=m, weight n) ≤ β) :
    (∑ n ∈ S, weight n *
      (orderedSourcePairs w (Ioc (position n) (position n+L))).card) ≤
        (L : ℝ)*β*(orderedSourcePairs w (Ioc a b)).card := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      orderedSourcePairs w (Ioc (position n) (position n+L)) =
        (orderedSourcePairs w (Ioc a b)).filter (fun pq =>
          pq.1 ∈ Ioc (position n) (position n+L) ∧ pq.2 ∈ Ioc (position n) (position n+L)) := by
    ext pq
    simp only [orderedSourcePairs,mem_filter,mem_offDiag,mem_Ioc]
    have hb := hwindow n hn
    omega
  calc
    _ = ∑ n ∈ S, weight n * ∑ pq ∈ orderedSourcePairs w (Ioc a b),
        if pq.1 ∈ Ioc (position n) (position n+L) ∧
          pq.2 ∈ Ioc (position n) (position n+L) then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hpairs n hn]
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    _ = ∑ pq ∈ orderedSourcePairs w (Ioc a b), ∑ n ∈ S, weight n *
        if pq.1 ∈ Ioc (position n) (position n+L) ∧
          pq.2 ∈ Ioc (position n) (position n+L) then (1 : ℝ) else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _pq ∈ orderedSourcePairs w (Ioc a b), (L : ℝ)*β :=
      sum_le_sum (fun pq _ => orderedPairReadMassLe S position weight L pq.1 pq.2 β hβ hw hatom)
    _ = _ := by simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all factorial target-fiber counts are bounded by the actual ordered source collisions, with no factor-of-two ambiguity. -/
theorem sourceWindowFactorialLeOrdered (w : ℕ → ℕ) (m L x₀ ell : ℕ) :
    (∑ x ∈ Ioc x₀ ell,
      (((Ioc m (m+L)).filter (fun q => shift w q=m+x)).card : ℝ) *
        ((((Ioc m (m+L)).filter (fun q => shift w q=m+x)).card : ℝ)-1)) ≤
      (orderedSourcePairs w (Ioc m (m+L))).card := by
  have h := fiber_ordered_pairs_le (Ioc m (m+L)) (Ioc (x₀+m) (ell+m)) (shift w)
  have hr : (∑ h ∈ Ioc (x₀+m) (ell+m),
      (((Ioc m (m+L)).filter (fun q => shift w q=h)).card : ℝ) *
        ((((Ioc m (m+L)).filter (fun q => shift w q=h)).card : ℝ)-1)) ≤
      (orderedSourcePairs w (Ioc m (m+L))).card := by
    simp_rw [nat_factorial_two_cast]
    exact_mod_cast h
  rw [←sum_Ioc_shift (fun h =>
      (((Ioc m (m+L)).filter (fun q => shift w q=h)).card : ℝ) *
        ((((Ioc m (m+L)).filter (fun q => shift w q=h)).card : ℝ)-1)) x₀ ell m] at hr
  simpa only [Nat.add_comm m] using hr

end LambertDigits.Additive
#print axioms LambertDigits.Additive.orderedWindowPairMeanLe
#print axioms LambertDigits.Additive.sourceWindowFactorialLeOrdered
