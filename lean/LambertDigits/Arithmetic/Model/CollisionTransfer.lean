import LambertDigits.Arithmetic.Model.Multiple
import LambertDigits.Arithmetic.Model.RecoveryMean
import LambertDigits.Arithmetic.Model.ClassesExceptions

/-! # Arithmetic source pairs and the model collision statistic

Paper: Proposition B.45(i), `eq:arith-pair-transfer`, lines 1748–1785.
The pairs in this file are unordered pairs of positive sources on the
specified source interval.  The height is not separately truncated.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

/-- Unordered source pairs, counted once by the strict source ordering. -/
def collisionPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ hPlus p.1 = hPlus p.2

def intervalCollisionCount (a b : ℕ) : ℕ := (collisionPairs (Ioc a b)).card

/-- The literal source-scale statistic `C⁽ω⁾₊(u)` in Proposition.
-/
def Cplus (u : ℝ) : ℝ := intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ / u

theorem Cplus_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Cplus u := by
  unfold Cplus
  positivity

theorem collisionPairs_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    collisionPairs S ⊆ collisionPairs T := by
  intro p hp
  simp only [collisionPairs, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hST hp.1.1, hST hp.1.2⟩, hp.2⟩

theorem collisionPairs_card_eq_sum (S : Finset ℕ) :
    (collisionPairs S).card =
      ∑ q ∈ S, (S.filter fun p => p < q ∧ hPlus p = hPlus q).card := by
  simp only [collisionPairs, card_filter, sum_product]
  rw [sum_comm]

/-- A collision with an earlier source can move by at most `log₂ U`. -/
theorem earlier_collision_displacement {p q U : ℕ}
    (hp : 1 ≤ p) (hpU : p ≤ U) (heq : hPlus p = hPlus q) :
    q ≤ p + Nat.log 2 U := by
  have homega := (omega_le_natLog (by omega : p ≠ 0)).trans
    (Nat.log_mono_right hpU)
  have hsource := source_le_height q
  unfold hPlus at heq hsource
  omega

/-- Explicit partner bound, uniform over an arbitrary source subset. -/
theorem earlier_collision_card_le (S : Finset ℕ) (U q : ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ U) :
    (S.filter fun p => p < q ∧ hPlus p = hPlus q).card ≤ Nat.log 2 U := by
  have hsub : (S.filter fun p => p < q ∧ hPlus p = hPlus q) ⊆
      Ico (q - Nat.log 2 U) q := by
    intro p hp
    obtain ⟨hpS, hpq, heq⟩ := mem_filter.mp hp
    have hd := earlier_collision_displacement (hS p hpS).1 (hS p hpS).2 heq
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  calc
    _ ≤ (Ico (q - Nat.log 2 U) q).card := card_le_card hsub
    _ ≤ _ := by simp only [Nat.card_Ico]; omega

theorem intervalCollisionCount_le (a b : ℕ) :
    intervalCollisionCount a b ≤ (b - a) * Nat.log 2 b := by
  rw [intervalCollisionCount, collisionPairs_card_eq_sum]
  calc
    _ ≤ ∑ q ∈ Ioc a b, Nat.log 2 b := by
      apply sum_le_sum
      intro q hq
      exact earlier_collision_card_le (Ioc a b) b q
        (fun p hp => ⟨by have := (mem_Ioc.mp hp).1; omega, (mem_Ioc.mp hp).2⟩)
    _ = _ := by simp

/-- Extending the upper source boundary by `B` introduces at most
`B log₂(b+B)` additional pairs.  No height restriction is imposed. -/
theorem intervalCollisionCount_extend (a b B : ℕ) :
    intervalCollisionCount a (b + B) ≤
      intervalCollisionCount a b + B * Nat.log 2 (b + B) := by
  let newPairs := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    fun p => p.1 < p.2 ∧ hPlus p.1 = hPlus p.2
  have hsub : collisionPairs (Ioc a (b + B)) ⊆ collisionPairs (Ioc a b) ∪ newPairs := by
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
  have hnew : newPairs.card ≤ B * Nat.log 2 (b + B) := by
    have heq : newPairs.card = ∑ q ∈ Ioc b (b + B),
        ((Ioc a (b + B)).filter fun p => p < q ∧ hPlus p = hPlus q).card := by
      simp only [newPairs, card_filter, sum_product]
      rw [sum_comm]
    rw [heq]
    calc
      _ ≤ ∑ q ∈ Ioc b (b + B), Nat.log 2 (b + B) := by
        apply sum_le_sum
        intro q hq
        exact earlier_collision_card_le (Ioc a (b + B)) (b + B) q
          (fun p hp => ⟨by have := (mem_Ioc.mp hp).1; omega, (mem_Ioc.mp hp).2⟩)
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

/-- Ordered distinct collisions are twice the strict-order pair count. -/
theorem ordered_collision_card_finset (S : Finset ℕ) :
    (S.offDiag.filter fun p => hPlus p.1 = hPlus p.2).card = 2 * (collisionPairs S).card := by
  let T := S.offDiag.filter fun p => hPlus p.1 = hPlus p.2
  have hlo : T.filter (fun p => p.1 < p.2) = collisionPairs S := by
    ext p
    simp only [T, collisionPairs, mem_filter, mem_offDiag, mem_product]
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

/-- A fixed source pair can be read at at most `L` starting positions.
This uses the atom bound for the starting position itself, before any
comparison with an interval-uniform probability law. -/
theorem pair_read_mass_le (S : Finset ℕ) (position : ℕ → ℕ) (weight : ℕ → ℝ)
    (L p q : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β)
    (hpq : p < q) :
    (∑ n ∈ S, weight n * if position n < p ∧ q ≤ position n + L then 1 else 0) ≤
      (L : ℝ) * β := by
  let T := Ico (p - L) p
  have hread : (S.filter fun n => position n < p ∧ q ≤ position n + L) ⊆
      S.filter fun n => position n ∈ T := by
    intro n hn
    obtain ⟨hnS, hlo, hhi⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnS, mem_Ico.mpr ⟨by omega, hlo⟩⟩
  calc
    _ = ∑ n ∈ S with position n < p ∧ q ≤ position n + L, weight n := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ ≤ ∑ n ∈ S with position n ∈ T, weight n :=
      sum_le_sum_of_subset_of_nonneg hread (fun n hn _ => hw n (mem_filter.mp hn).1)
    _ = ∑ m ∈ T, ∑ n ∈ S with position n = m, weight n :=
      (sum_fiberwise_eq_sum_filter S T position weight).symm
    _ ≤ ∑ m ∈ T, β := sum_le_sum (fun m hm => hatom m)
    _ = (T.card : ℝ) * β := by simp
    _ ≤ (L : ℝ) * β := by
      apply mul_le_mul_of_nonneg_right _ hβ
      have hc : T.card ≤ L := by simp only [T, Nat.card_Ico]; omega
      exact_mod_cast hc

/-- Finite Fubini counting of source pairs in the word windows being read. -/
theorem mean_window_collision_le (S : Finset ℕ) (position : ℕ → ℕ)
    (weight : ℕ → ℝ) (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * intervalCollisionCount (position n) (position n + L)) ≤
      (L : ℝ) * β * intervalCollisionCount a b := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      collisionPairs (Ioc (position n) (position n + L)) =
        (collisionPairs (Ioc a b)).filter
          (fun p => position n < p.1 ∧ p.2 ≤ position n + L) := by
    ext p
    simp only [collisionPairs, mem_filter, mem_product, mem_Ioc]
    have hbounds := hwindow n hn
    omega
  calc
    _ = ∑ n ∈ S, weight n * ∑ p ∈ collisionPairs (Ioc a b),
        if position n < p.1 ∧ p.2 ≤ position n + L then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [intervalCollisionCount, hpairs n hn]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ collisionPairs (Ioc a b), ∑ n ∈ S,
        weight n * if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ collisionPairs (Ioc a b), (L : ℝ) * β := by
      apply sum_le_sum
      intro p hp
      exact pair_read_mass_le S position weight L p.1 p.2 β hβ hw hatom
        (mem_filter.mp hp).2.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul, intervalCollisionCount]; ring

theorem cover_index_source_bounds {N : ℝ} {d n : ℕ}
    (hN : 0 ≤ N) (hd : 0 < d) (hn : n ∈ sample N) :
    ⌊N / d⌋₊ ≤ coverIndex d n ∧ coverIndex d n ≤ ⌊2 * (N / d)⌋₊ + 1 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hnr : N < (n : ℝ) := (Nat.floor_lt hN).mp hlo
  have hupper : (n : ℝ) ≤ 2 * N :=
    (by exact_mod_cast hhi : (n : ℝ) ≤ ⌊2 * N⌋₊).trans (Nat.floor_le (by positivity))
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · exact (Nat.floor_mono (div_le_div_of_nonneg_right hnr.le hdr.le)).trans
      (Nat.floor_le_ceil _)
  · have hh := (Nat.ceil_mono (div_le_div_of_nonneg_right hupper hdr.le)).trans
      (Nat.ceil_le_floor_add_one (2 * N / d))
    simpa only [coverIndex, mul_div_assoc] using hh

/-- The actual two-stage sample satisfies the source-pair atom comparison. -/
theorem sample_window_collision_le {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      intervalCollisionCount (coverIndex d n) (coverIndex d n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (Cplus (N / d) +
          ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)) / (N / d)) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsample := mean_window_collision_le (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1))
    (d * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hbound : (intervalCollisionCount ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1)) : ℝ) ≤
      intervalCollisionCount ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
        ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)) := by
    exact_mod_cast intervalCollisionCount_extend ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ (L + 1)
  refine hsample.trans ?_
  calc
    _ ≤ (L : ℝ) * (d * ((1 + 4 * Q / N) / N)) *
        (intervalCollisionCount ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
          ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      unfold Cplus
      field_simp

theorem Cplus_le_two_logb {u : ℝ} (hu : 1 ≤ u) : Cplus u ≤ 2 * logb 2 (2 * u) := by
  have hu0 : 0 < u := by linarith
  have hfloor : ⌊u⌋₊ ≤ ⌊2 * u⌋₊ := Nat.floor_mono (by linarith)
  have hsize : ((⌊2 * u⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) ≤ 2 * u := by
    rw [Nat.cast_sub hfloor]
    have hhi := Nat.floor_le (by positivity : 0 ≤ 2 * u)
    have hlo := Nat.lt_floor_add_one u
    linarith
  have hfloorpos : (0 : ℝ) < ⌊2 * u⌋₊ := by
    have hn : 1 ≤ ⌊2 * u⌋₊ := by
      have hle : (1 : ℝ) ≤ 2 * u := by linarith
      simpa using Nat.floor_mono hle
    exact_mod_cast (show 0 < ⌊2 * u⌋₊ by omega)
  have hlog : (Nat.log 2 ⌊2 * u⌋₊ : ℝ) ≤ logb 2 (2 * u) :=
    (natLog_le_logb ⌊2 * u⌋₊ 2).trans
      (logb_le_logb_of_le (by norm_num) hfloorpos (Nat.floor_le (by positivity)))
  have hpairs : (intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) ≤
      ((⌊2 * u⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) * Nat.log 2 ⌊2 * u⌋₊ := by
    exact_mod_cast intervalCollisionCount_le ⌊u⌋₊ ⌊2 * u⌋₊
  unfold Cplus
  apply (div_le_iff₀ hu0).mpr
  have hm := mul_le_mul hsize hlog (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * u)
  nlinarith

theorem shifted_source_fiber_card (m L h : ℕ) :
    ((Icc 1 L).filter fun j => hPlus (m + j) = h).card =
      ((Ioc m (m + L)).filter fun q => hPlus q = h).card := by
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

theorem nat_factorial_two_cast (h : ℕ) :
    (h : ℝ) * ((h : ℝ) - 1) = ((h * (h - 1) : ℕ) : ℝ) := by
  cases h <;> simp

/-- Unnormalised ordered-pair statistic of one finite target-list path. -/
def pairStatistic {J k : ℕ} (x : Fin k → Finset (Fin J)) : ℝ :=
  ∑ a : Fin J, (ReadField.hits x a : ℝ) * ((ReadField.hits x a : ℝ) - 1)

theorem pairStatistic_nonneg {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    0 ≤ pairStatistic x := by
  unfold pairStatistic
  simp_rw [nat_factorial_two_cast]
  positivity

theorem pairStatistic_mono {J k : ℕ} {x y : Fin k → Finset (Fin J)}
    (hxy : ∀ i, x i ⊆ y i) : pairStatistic x ≤ pairStatistic y := by
  unfold pairStatistic
  apply sum_le_sum
  intro a ha
  have hhit : ReadField.hits x a ≤ ReadField.hits y a := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hxy i (mem_filter.mp hi).2⟩
  rw [nat_factorial_two_cast, nat_factorial_two_cast]
  exact_mod_cast Nat.mul_le_mul hhit (Nat.sub_le_sub_right hhit 1)

theorem pairStatistic_le_of_card_sum {J k I : ℕ} (x : Fin k → Finset (Fin J))
    (hI : ∑ i, (x i).card ≤ I) : pairStatistic x ≤ (k : ℝ) * I := by
  have hh : (∑ a : Fin J, ReadField.hits x a * (ReadField.hits x a - 1)) ≤
      k * I := by
    calc
      _ ≤ ∑ a : Fin J, k * ReadField.hits x a := by
        apply sum_le_sum
        intro a ha
        have hhit : ReadField.hits x a ≤ k := by
          simpa only [ReadField.hits, card_univ, Fintype.card_fin] using
            card_filter_le univ (fun i => a ∈ x i)
        have hsub : ReadField.hits x a - 1 ≤ k := (Nat.sub_le _ _).trans hhit
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (ReadField.hits x a) hsub
      _ = k * ∑ i, (x i).card := by rw [← mul_sum, ReadField.sum_hits_eq_sum_card]
      _ ≤ _ := Nat.mul_le_mul_left k hI
  unfold pairStatistic
  simp_rw [nat_factorial_two_cast]
  exact_mod_cast hh

theorem source_window_factorial_le (m L x0 ell : ℕ) :
    (∑ x ∈ Ioc x0 ell,
      (((Ioc m (m + L)).filter fun q => hPlus q = m + x).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => hPlus q = m + x).card : ℝ) - 1)) ≤
      2 * intervalCollisionCount m (m + L) := by
  have hnat := fiber_ordered_pairs_le (Ioc m (m + L)) (Ioc (x0 + m) (ell + m)) hPlus
  rw [ordered_collision_card_finset] at hnat
  have hr : (∑ h ∈ Ioc (x0 + m) (ell + m),
      (((Ioc m (m + L)).filter fun q => hPlus q = h).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => hPlus q = h).card : ℝ) - 1)) ≤
      2 * intervalCollisionCount m (m + L) := by
    simp_rw [nat_factorial_two_cast]
    exact_mod_cast hnat
  rw [← sum_Ioc_shift (fun h =>
    (((Ioc m (m + L)).filter fun q => hPlus q = h).card : ℝ) *
      ((((Ioc m (m + L)).filter fun q => hPlus q = h).card : ℝ) - 1)) x0 ell m] at hr
  simpa only [Nat.add_comm m] using hr

namespace PaperArray

open PaperParameter

theorem full_arith_list_hits_eq (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (a : Fin (J Y η)) :
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
    ReadField.hits (fullArithList Y η s n) a =
      ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
        fun q => hPlus q = coverIndex c.1 n + c.2).card := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (x0 Y) (ell Y) := hc.2
  change ReadField.hits (fullArithList Y η s n) a =
    ((Ioc (coverIndex c.val.1 n) (coverIndex c.val.1 n + LPrime Y)).filter
      fun q => hPlus q = coverIndex c.val.1 n + c.val.2).card
  rw [← shifted_source_fiber_card]
  symm
  unfold ReadField.hits
  let sourceSet := (Icc 1 (LPrime Y)).filter
    fun j => hPlus (coverIndex c.val.1 n + j) = coverIndex c.val.1 n + c.val.2
  have ht (j : ℕ) (hj : j ∈ sourceSet) : sourceShift c.val.1 s.val j < k Y :=
    (source_shift_lt (dilations_pos hd) (dilations_le hd)
      (mem_Icc.mp (mem_filter.mp hj).1).2 s.val).trans_le (Nat.le_succ _)
  apply card_bij (fun j hj => (⟨sourceShift c.val.1 s.val j, ht j hj⟩ : Fin (k Y)))
  · intro j hj
    have hj' := mem_filter.mp hj
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_plus_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj'.1).1, (mem_Icc.mp hj'.1).2, rfl, hj'.2⟩
  · intro j hj j' hj' heq
    exact source_shift_injective (dilations_pos hd) s.val (congrArg Fin.val heq)
  · intro i hi
    have hraw := (mem_encode_list_iff _ a).mp (mem_filter.mp hi).2
    obtain ⟨_, _, _, _, j, hj1, hjL, htj, hland⟩ := mem_raw_plus_list_iff.mp hraw
    refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL⟩, hland⟩, ?_⟩
    exact Fin.ext htj

theorem full_arith_list_pair_statistic_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList Y η s n) ≤
      2 * ∑ d ∈ words Y η,
        (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
  let f : ℕ × ℕ → ℝ := fun c =>
    (((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => hPlus q = coverIndex c.1 n + c.2).card : ℝ) *
    ((((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => hPlus q = coverIndex c.1 n + c.2).card : ℝ) - 1)
  have heq : pairStatistic (fullArithList Y η s n) =
      ∑ c ∈ cells (words Y η) (x0 Y) (ell Y), f c := by
    calc
      _ = ∑ a : Fin (J Y η),
          f ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val := by
        unfold pairStatistic
        apply sum_congr rfl
        intro a ha
        rw [full_arith_list_hits_eq]
      _ = _ := sum_cells_encoding (words Y η) (x0 Y) (ell Y) f
  rw [heq]
  simp only [cells, sum_product, f]
  calc
    _ ≤ ∑ d ∈ words Y η,
        2 * (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
      exact sum_le_sum (fun d hd => source_window_factorial_le (coverIndex d n)
        (LPrime Y) (x0 Y) (ell Y))
    _ = _ := (mul_sum _ _ _).symm

end PaperArray

namespace DiscreteDistribution

theorem mean_summable_bounded {A : Type} (p : DiscreteDistribution A)
    (f : A → ℝ) (R : ℝ) (hf0 : ∀ a, 0 ≤ f a) (hfR : ∀ a, f a ≤ R) :
    Summable (fun a => p.mass a * f a) := by
  exact Summable.of_nonneg_of_le (fun a => mul_nonneg (p.nonneg a) (hf0 a))
    (fun a => mul_le_mul_of_nonneg_left (hfR a) (p.nonneg a))
    (p.sum.summable.mul_right R)

theorem mean_global_error_bounded {A : Type} (p : DiscreteDistribution A)
    (f g : A → ℝ) (schlecht : A → Prop) (R : ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hfR : ∀ a, f a ≤ R)
    (hg0 : ∀ a, 0 ≤ g a) (hgR : ∀ a, g a ≤ R)
    (hgleich : ∀ a, p.mass a ≠ 0 → ¬schlecht a → f a = g a) :
    |p.mean f - p.mean g| ≤ R * p.eventMass schlecht := by
  have hbad : Summable (fun a => if schlecht a then p.mass a * R else 0) := by
    convert (p.sum.summable.mul_right R).indicator {a | schlecht a} using 1 <;> rfl
  have hsumf := p.mean_summable_bounded f R hf0 hfR
  have hsumg := p.mean_summable_bounded g R hg0 hgR
  unfold mean
  rw [← hsumf.tsum_sub hsumg]
  have hnorm := tsum_of_norm_bounded hbad.hasSum
    (f := fun a => p.mass a * f a - p.mass a * g a) (fun a => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (p.nonneg a)]
      by_cases ha : schlecht a
      · rw [if_pos ha]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hf0 a, hgR a], by linarith [hfR a, hg0 a]⟩)
          (p.nonneg a)
      · rw [if_neg ha]
        by_cases hp : p.mass a = 0
        · simp only [hp, zero_mul, le_refl]
        · rw [hgleich a hp ha, sub_self, abs_zero, mul_zero])
  have heq : (∑' a, if schlecht a then p.mass a * R else 0) =
      R * p.eventMass schlecht := by
    unfold eventMass
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    split_ifs <;> ring
  simpa only [Real.norm_eq_abs, heq] using hnorm

theorem mean_fst_bounded {A B : Type} (p : DiscreteDistribution (A × B))
    (f : A → ℝ) (R : ℝ) (hf0 : ∀ a, 0 ≤ f a) (hfR : ∀ a, f a ≤ R) :
    p.mean (fun ab => f ab.1) = ∑' a, (p.image Prod.fst).mass a * f a := by
  unfold mean
  rw [(p.mean_summable_bounded (fun ab => f ab.1) R (fun ab => hf0 ab.1)
    (fun ab => hfR ab.1)).tsum_prod]
  apply tsum_congr
  intro a
  rw [p.image_fst_mass]
  exact (p.sum.summable.prod_factor a).tsum_mul_right (f a)

end DiscreteDistribution

theorem ReadField.ptwo_eq_weighted {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) :
    F.Ptwo = ∑ s, F.π s * ∑ x, F.P s x * pairStatistic x := by
  unfold ReadField.Ptwo ReadField.expectation pairStatistic
  apply sum_congr rfl
  intro s hs
  congr 1
  rw [sum_comm]
  simp only [mul_sum]

namespace PaperArray

open PaperParameter

theorem full_arith_list_card_sum_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k Y), (fullArithList Y η s n i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
      exact sum_le_sum (fun i hi => card_plus_list_le _ _ _ _ _ _ _ _)
    _ = ∑ t ∈ range (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val t).card :=
      Fin.sum_univ_eq_sum_range
        (fun t : ℕ => (shiftIncidences (words Y η) (LPrime Y) s.val t).card) (k Y)
    _ ≤ _ := sum_shift_incidences_le (words Y η) (range (k Y)) (LPrime Y) s.val

theorem arith_list_subset_full (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    arithList Y η gut s n i ⊆ fullArithList Y η s n i := by
  unfold arithList
  rw [plus_list_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem arith_list_pair_statistic_le_bound (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList Y η gut s n) ≤ (k Y : ℝ) * I Y η := by
  exact (pairStatistic_mono (arith_list_subset_full Y η gut s n)).trans
    (pairStatistic_le_of_card_sum _ (full_arith_list_card_sum_le Y η s n))

theorem model_lists_path_card_sum_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    (∑ i : Fin (k Y), (modelListsPath Y η gut s nz i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i hi
      unfold modelListsPath list
      rw [card_target_list]
      exact card_raw_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem model_lists_path_pair_statistic_le_bound (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    pairStatistic (modelListsPath Y η gut s nz) ≤ (k Y : ℝ) * I Y η :=
  pairStatistic_le_of_card_sum _ (model_lists_path_card_sum_le Y η gut s nz)

theorem model_coupling_mean_n_bounded (Y : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (f : ℕ → ℝ) (R : ℝ) (hf0 : ∀ n, 0 ≤ f n) (hfR : ∀ n, f n ≤ R) :
    K.law.mean (fun nz => f nz.1) = ∑ n ∈ probe Y, sampleWeight Y s n * f n := by
  rw [K.law.mean_fst_bounded f R hf0 hfR]
  simp_rw [model_coupling_arith_image]
  exact tsum_eq_sum (fun n hn => by simp [sampleWeight, classSample, hn])

theorem model_field_ptwo_eq (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (modelField Y η gut K).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelListsPath Y η gut s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [model_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

/-- The pair test has size at most `k I`; the global coupling error therefore
costs `k I` times its probability.  Rest values need not be independent. -/
theorem model_coupling_pair_comparison (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => pairStatistic (modelListsPath Y η gut s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η gut s n)) +
      (k Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  let R : ℝ := (k Y : ℝ) * I Y η
  have hR : 0 ≤ R := by positivity
  have hh := K.law.mean_global_error_bounded
    (fun nz => pairStatistic (modelListsPath Y η gut s nz))
    (fun nz => pairStatistic (arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) R
    (fun _ => pairStatistic_nonneg _) (model_lists_path_pair_statistic_le_bound Y η gut s)
    (fun _ => pairStatistic_nonneg _) (fun nz => arith_list_pair_statistic_le_bound Y η gut s nz.1)
    (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr ⟨t, ht, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      congr 1
      funext i
      exact model_list_eq_arith_list Y η gut s K nz hnz hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n_bounded Y s K
    (fun n => pairStatistic (arithList Y η gut s n)) R
    (fun _ => pairStatistic_nonneg _) (arith_list_pair_statistic_le_bound Y η gut s)
  rw [hg] at hh
  rw [hc] at hu
  have hevents : K.law.eventMass (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) ≤
      4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    linarith
  have herr := mul_le_mul_of_nonneg_left hevents hR
  change _ ≤ _ + R * _
  linarith [le_abs_self (K.law.mean (fun nz => pairStatistic (modelListsPath Y η gut s nz)) -
    ∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η gut s n))]

/-- Restoring discarded incidences and excluded classes can only increase
the nonnegative arithmetic pair count. -/
theorem kernel_field_ptwo_le_source_sample (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n *
        (2 * ∑ d ∈ words Y η,
          (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
      (k Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) := by
  change (modelField Y η (goodClass Y) K).Ptwo ≤ _
  rw [model_field_ptwo_eq]
  have hbound (s : Fin (Q Y)) :
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η (goodClass Y) s n)) ≤
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ)) := by
    exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      ((pairStatistic_mono (arith_list_subset_full Y η (goodClass Y) s n)).trans
        (full_arith_list_pair_statistic_le Y η s n)) (sample_weight_nonneg Y s n))
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
          (k Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0))) := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact (model_coupling_pair_comparison Y η (goodClass Y) s (K s) hdQ hdP hcover hPU).trans
        (add_le_add (hbound s) le_rfl)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [class_mean_eq_assembly]
      congr 1
      simp only [← mul_assoc, ← sum_mul, initial_weight_sum, one_mul]
      congr 1
      calc
        _ = ((k Y : ℝ) * I Y η) *
            ∑ s : Fin (Q Y), initialWeight Y s *
              ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro s hs
          ring
        _ = _ := by
          rw [class_mean_eq_assembly]
          unfold restCapMass
          congr 1
          apply sum_congr rfl
          intro n hn
          congr 1
          by_cases h : ∃ t ∈ candidates Y, w Y <
            ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
            simp only [remainderCapping, h, if_true, if_false]

def collisionBoundary (u : ℝ) (L : ℕ) : ℝ :=
  ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * u⌋₊ + (L + 1)) / u

def dilationCollisionMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, Cplus (N Y / d)) / M Y η

def collisionBoundaryMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, collisionBoundary (N Y / d) (LPrime Y)) / M Y η

/-- The mean over the full half-dyadic dilation family of Proposition.
-/
def collisionMean (Y : ℝ) : ℝ := dilationCollisionMean Y (1 / 2)

theorem words_half_eq_full (Y : ℝ) : words Y (1 / 2) = fullWords Y := by
  rw [words, dilations_eq_ioc (D Y) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have heq : (1 - (1 / 2 : ℝ)) * D Y = (D Y : ℝ) / 2 := by ring
  rw [heq, Nat.floor_div_ofNat, Nat.floor_natCast]
  rfl

theorem collisionMean_eq (Y : ℝ) :
    collisionMean Y = (∑ d ∈ fullWords Y, Cplus (N Y / d)) / (fullWords Y).card := by
  simp only [collisionMean, dilationCollisionMean, M, words_half_eq_full]

theorem sourceSample_pair_transfer (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ d ∈ words Y η,
        (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ d ∈ words Y η, (Cplus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ d ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * ∑ d ∈ words Y η,
        (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (Cplus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sample_window_collision_le (Q_pos Y) hN
        (dilations_pos hd) (LPrime Y))
    _ = _ := by rw [← mul_sum]; ring

/-- The finite arithmetic pair transfer before taking any limit. -/
theorem kernel_field_ptwo_transfer_finite (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ d ∈ words Y η, (Cplus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y))) +
      (k Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) :=
  (kernel_field_ptwo_le_source_sample Y η K hdQ hdP hcover hPU).trans
    (add_le_add (sourceSample_pair_transfer Y η hN) le_rfl)

theorem kernel_field_ptwo_transfer_normalized (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo / I Y η ≤
      2 * (1 + 4 * Q Y / N Y) * (dilationCollisionMean Y η + collisionBoundaryMean Y η) +
        (k Y : ℝ) * (4 / lambda Y ^ 4 + restCapMass Y) := by
  have hIr : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [I, h] at hI
  have hL : LPrime Y ≠ 0 := by
    intro h
    have hz : I Y η = 0 := by change M Y η * LPrime Y = 0; rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LPrime Y : ℝ) ≠ 0 := by exact_mod_cast hL
  apply (div_le_iff₀ hIr).mpr
  refine (kernel_field_ptwo_transfer_finite Y η K hN hdQ hdP hcover hPU).trans_eq ?_
  unfold dilationCollisionMean collisionBoundaryMean I
  rw [sum_add_distrib]
  push_cast
  field_simp
  <;> ring

end PaperArray

#print axioms intervalCollisionCount_extend
#print axioms mean_window_collision_le
#print axioms sample_window_collision_le
#print axioms PaperArray.full_arith_list_pair_statistic_le
#print axioms PaperArray.model_field_ptwo_eq
#print axioms PaperArray.kernel_field_ptwo_le_source_sample
#print axioms PaperArray.kernel_field_ptwo_transfer_normalized

end LambertDigits.Arithmetic.Model
