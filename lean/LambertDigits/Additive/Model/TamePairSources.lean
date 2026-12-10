import LambertDigits.Additive.Model.TamePairRatesDefinitions

/-!
# Actual source windows and the logarithmic pair boundary

The finite Fubini count uses the same positive sources and unordered
pairs as `C_f`. Only the extension boundary needs the local C-bound;
the window and fiber identities hold for every f.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

def intervalCollisionCount_f (f : ℕ → ℕ) (a b : ℕ) : ℕ :=
  (plusPairsF f (Ioc a b)).card

theorem intervalCollisionCount_f_extend {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (a b B : ℕ) :
    intervalCollisionCount_f f a (b + B) ≤
      intervalCollisionCount_f f a b + B * (C * Nat.log 2 (b + B)) := by
  let newPairs := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    fun p => p.1 < p.2 ∧ shift f p.1 = shift f p.2
  have hsub : plusPairsF f (Ioc a (b + B)) ⊆ plusPairsF f (Ioc a b) ∪ newPairs := by
    intro p hp
    obtain ⟨hp12, hpq, heq⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    have hp1' := mem_Ioc.mp hp1
    have hp2' := mem_Ioc.mp hp2
    by_cases hq : p.2 ≤ b
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨hp1'.1, by omega⟩, mem_Ioc.mpr ⟨hp2'.1, hq⟩⟩, hpq, heq⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨hp1, mem_Ioc.mpr ⟨Nat.lt_of_not_ge hq, hp2'.2⟩⟩, hpq, heq⟩
  have hnew : newPairs.card ≤ B * (C * Nat.log 2 (b + B)) := by
    have heq : newPairs.card = ∑ q ∈ Ioc b (b + B),
        ((Ioc a (b + B)).filter fun p =>
          p < q ∧ shift f p = shift f q).card := by
      simp only [newPairs, card_filter, sum_product]
      rw [sum_comm]
    rw [heq]
    calc
      _ ≤ ∑ q ∈ Ioc b (b + B), C * Nat.log 2 (b + B) := by
        apply sum_le_sum
        intro q hq
        exact earlier_plus_partners_card_le hf hC (Ioc a (b + B)) (b + B) q
          (fun p hp => ⟨by have := (mem_Ioc.mp hp).1; omega, (mem_Ioc.mp hp).2⟩)
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

theorem ordered_collision_f_card_finset (f : ℕ → ℕ) (S : Finset ℕ) :
    (S.offDiag.filter fun p => shift f p.1 = shift f p.2).card =
      2 * (plusPairsF f S).card := by
  let T := S.offDiag.filter fun p => shift f p.1 = shift f p.2
  have hlo : T.filter (fun p => p.1 < p.2) = plusPairsF f S := by
    ext p
    simp only [T, plusPairsF, mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq, _⟩, heq⟩, hlt⟩
      exact ⟨⟨hp, hq⟩, hlt, heq⟩
    · rintro ⟨⟨hp, hq⟩, hlt, heq⟩
      exact ⟨⟨⟨hp, hq, ne_of_lt hlt⟩, heq⟩, hlt⟩
  have hswap : (T.filter (fun p => ¬p.1 < p.2)).card =
      (T.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => Prod.swap p)
    · intro p hp
      simp only [T, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, heq.symm⟩, by omega⟩
    · intro p _ q _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [T, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, heq.symm⟩, by omega⟩
  have hs := card_filter_add_card_filter_not (s := T) (fun p => p.1 < p.2)
  rw [hswap, hlo] at hs
  simpa only [two_mul] using hs.symm

theorem mean_window_collision_f_le (f : ℕ → ℕ) (S : Finset ℕ)
    (position : ℕ → ℕ) (weight : ℕ → ℝ) (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * intervalCollisionCount_f f (position n) (position n + L)) ≤
      (L : ℝ) * β * intervalCollisionCount_f f a b := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      plusPairsF f (Ioc (position n) (position n + L)) =
        (plusPairsF f (Ioc a b)).filter
          (fun p => position n < p.1 ∧ p.2 ≤ position n + L) := by
    ext p
    simp only [plusPairsF, mem_filter, mem_product, mem_Ioc]
    have hbounds := hwindow n hn
    omega
  calc
    _ = ∑ n ∈ S, weight n * ∑ p ∈ plusPairsF f (Ioc a b),
        if position n < p.1 ∧ p.2 ≤ position n + L then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [intervalCollisionCount_f, hpairs n hn]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ plusPairsF f (Ioc a b), ∑ n ∈ S,
        weight n * if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ plusPairsF f (Ioc a b), (L : ℝ) * β := by
      apply sum_le_sum
      intro p hp
      exact pair_read_mass_le S position weight L p.1 p.2 β hβ hw hatom
        (mem_filter.mp hp).2.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul, intervalCollisionCount_f]; ring

theorem sample_window_collision_f_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {N : ℝ} {Q d : ℕ} (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      intervalCollisionCount_f f (coverIndex d n) (coverIndex d n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (C_f f (N / d) + TameModel.collisionBoundary_f C (N / d) L) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsample := mean_window_collision_f_le f (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1))
    (d * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hbound : (intervalCollisionCount_f f ⌊N / d⌋₊
      (⌊2 * (N / d)⌋₊ + (L + 1)) : ℝ) ≤
      intervalCollisionCount_f f ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
        ((L + 1 : ℕ) : ℝ) * ((C : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1))) := by
    exact_mod_cast intervalCollisionCount_f_extend hf hC ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ (L + 1)
  refine hsample.trans ?_
  calc
    _ ≤ (L : ℝ) * (d * ((1 + 4 * Q / N) / N)) *
        (intervalCollisionCount_f f ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
          ((L + 1 : ℕ) : ℝ) * ((C : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      unfold C_f intervalCollisionCount_f TameModel.collisionBoundary_f
        PaperArray.collisionBoundary
      field_simp
      <;> ring

theorem shifted_source_fiber_f_card (f : ℕ → ℕ) (m L h : ℕ) :
    ((Icc 1 L).filter fun j => shift f (m + j) = h).card =
      ((Ioc m (m + L)).filter fun q => shift f q = h).card := by
  apply card_bij (fun j _ => m + j)
  · intro j hj
    obtain ⟨hj, hh⟩ := mem_filter.mp hj
    have hj' := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hh⟩
  · intro j _ j' _ heq
    omega
  · intro q hq
    obtain ⟨hq, hh⟩ := mem_filter.mp hq
    have hq' := mem_Ioc.mp hq
    refine ⟨q - m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simpa only [Nat.add_sub_of_le hq'.1.le] using hh
    · omega

theorem source_window_factorial_f_le (f : ℕ → ℕ) (m L x0 ell : ℕ) :
    (∑ x ∈ Ioc x0 ell,
      (((Ioc m (m + L)).filter fun q => shift f q = m + x).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => shift f q = m + x).card : ℝ) - 1)) ≤
      2 * intervalCollisionCount_f f m (m + L) := by
  have hnat := fiber_ordered_pairs_le (Ioc m (m + L)) (Ioc (x0 + m) (ell + m))
    (shift f)
  rw [ordered_collision_f_card_finset] at hnat
  have hr : (∑ h ∈ Ioc (x0 + m) (ell + m),
      (((Ioc m (m + L)).filter fun q => shift f q = h).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => shift f q = h).card : ℝ) - 1)) ≤
      2 * intervalCollisionCount_f f m (m + L) := by
    simp_rw [nat_factorial_two_cast]
    exact_mod_cast hnat
  rw [← sum_Ioc_shift (fun h =>
    (((Ioc m (m + L)).filter fun q => shift f q = h).card : ℝ) *
      ((((Ioc m (m + L)).filter fun q => shift f q = h).card : ℝ) - 1)) x0 ell m] at hr
  simpa only [Nat.add_comm m] using hr

#print axioms intervalCollisionCount_f_extend
#print axioms sample_window_collision_f_le
#print axioms source_window_factorial_f_le

end LambertDigits.Additive.Model
