import LambertDigits.Arithmetic.Model.MinusRecoveryPoint
import LambertDigits.Arithmetic.Model.CollisionTransferSharp

/-!
# Arithmetic pair transfer for n − ω(n)

Source pairs are unordered and counted exactly once by p<q.
The source interval is (u,2u], without an additional restriction
on their common height. The global coupling has sharp cost L′·I
times its error probability; boundary and error quantities are
reused from the sign independent plus transfer.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model
set_option backward.isDefEq.respectTransparency false

/-- Unordered source pairs, counted once by the strict source ordering. -/
def collisionPairsMinus (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ hMinus p.1 = hMinus p.2

def intervalCollisionCountMinus (a b : ℕ) : ℕ := (collisionPairsMinus (Ioc a b)).card

/-- The literal source-scale statistic `C⁽ω⁾₋(u)` in Proposition.
-/
def Cminus (u : ℝ) : ℝ := intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ / u

theorem Cminus_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Cminus u := by
  unfold Cminus
  positivity

theorem collisionPairsMinus_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    collisionPairsMinus S ⊆ collisionPairsMinus T := by
  intro p hp
  simp only [collisionPairsMinus, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hST hp.1.1, hST hp.1.2⟩, hp.2⟩

theorem collisionPairsMinus_card_eq_sum (S : Finset ℕ) :
    (collisionPairsMinus S).card =
      ∑ q ∈ S, (S.filter fun p => p < q ∧ hMinus p = hMinus q).card := by
  simp only [collisionPairsMinus, card_filter, sum_product]
  rw [sum_comm]

/-- A collision with an earlier source can move by at most `log₂ U`. -/
theorem earlier_collision_displacement_minus {p q U : ℕ}
    (hq : 1 ≤ q) (hqU : q ≤ U) (heq : hMinus p = hMinus q) :
    q ≤ p + Nat.log 2 U := by
  have homega := (omega_le_natLog (by omega : q ≠ 0)).trans
    (Nat.log_mono_right hqU)
  have hpomega := two_mul_omega_le p
  have hqomega := two_mul_omega_le q
  unfold hMinus at heq
  omega

/-- Explicit partner bound, uniform over an arbitrary source subset. -/
theorem earlier_collision_card_le_minus (S : Finset ℕ) (U q : ℕ)
    (hq : 1 ≤ q) (hqU : q ≤ U) :
    (S.filter fun p => p < q ∧ hMinus p = hMinus q).card ≤ Nat.log 2 U := by
  have hsub : (S.filter fun p => p < q ∧ hMinus p = hMinus q) ⊆
      Ico (q - Nat.log 2 U) q := by
    intro p hp
    obtain ⟨_, hpq, heq⟩ := mem_filter.mp hp
    have hd := earlier_collision_displacement_minus hq hqU heq
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  calc
    _ ≤ (Ico (q - Nat.log 2 U) q).card := card_le_card hsub
    _ ≤ _ := by simp only [Nat.card_Ico]; omega

theorem intervalCollisionCountMinus_le (a b : ℕ) :
    intervalCollisionCountMinus a b ≤ (b - a) * Nat.log 2 b := by
  rw [intervalCollisionCountMinus, collisionPairsMinus_card_eq_sum]
  calc
    _ ≤ ∑ q ∈ Ioc a b, Nat.log 2 b := by
      apply sum_le_sum
      intro q hq
      exact earlier_collision_card_le_minus (Ioc a b) b q
        (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2
    _ = _ := by simp

/-- Extending the upper source boundary by `B` introduces at most
`B log₂(b+B)` additional pairs.  No height restriction is imposed. -/
theorem intervalCollisionCountMinus_extend (a b B : ℕ) :
    intervalCollisionCountMinus a (b + B) ≤
      intervalCollisionCountMinus a b + B * Nat.log 2 (b + B) := by
  let newPairs := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    fun p => p.1 < p.2 ∧ hMinus p.1 = hMinus p.2
  have hsub : collisionPairsMinus (Ioc a (b + B)) ⊆ collisionPairsMinus (Ioc a b) ∪ newPairs := by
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
        ((Ioc a (b + B)).filter fun p => p < q ∧ hMinus p = hMinus q).card := by
      simp only [newPairs, card_filter, sum_product]
      rw [sum_comm]
    rw [heq]
    calc
      _ ≤ ∑ q ∈ Ioc b (b + B), Nat.log 2 (b + B) := by
        apply sum_le_sum
        intro q hq
        exact earlier_collision_card_le_minus (Ioc a (b + B)) (b + B) q
          (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

/-- Ordered distinct collisions are twice the strict-order pair count. -/
theorem ordered_collision_card_finset_minus (S : Finset ℕ) :
    (S.offDiag.filter fun p => hMinus p.1 = hMinus p.2).card = 2 * (collisionPairsMinus S).card := by
  let T := S.offDiag.filter fun p => hMinus p.1 = hMinus p.2
  have hlo : T.filter (fun p => p.1 < p.2) = collisionPairsMinus S := by
    ext p
    simp only [T, collisionPairsMinus, mem_filter, mem_offDiag, mem_product]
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

/-- Finite Fubini counting of source pairs in the word windows being read. -/
theorem mean_window_collision_minus_le (S : Finset ℕ) (position : ℕ → ℕ)
    (weight : ℕ → ℝ) (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * intervalCollisionCountMinus (position n) (position n + L)) ≤
      (L : ℝ) * β * intervalCollisionCountMinus a b := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      collisionPairsMinus (Ioc (position n) (position n + L)) =
        (collisionPairsMinus (Ioc a b)).filter
          (fun p => position n < p.1 ∧ p.2 ≤ position n + L) := by
    ext p
    simp only [collisionPairsMinus, mem_filter, mem_product, mem_Ioc]
    have hbounds := hwindow n hn
    omega
  calc
    _ = ∑ n ∈ S, weight n * ∑ p ∈ collisionPairsMinus (Ioc a b),
        if position n < p.1 ∧ p.2 ≤ position n + L then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [intervalCollisionCountMinus, hpairs n hn]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ collisionPairsMinus (Ioc a b), ∑ n ∈ S,
        weight n * if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ collisionPairsMinus (Ioc a b), (L : ℝ) * β := by
      apply sum_le_sum
      intro p hp
      exact pair_read_mass_le S position weight L p.1 p.2 β hβ hw hatom
        (mem_filter.mp hp).2.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul, intervalCollisionCountMinus]; ring

/-- The actual two-stage sample satisfies the source-pair atom comparison. -/
theorem sample_window_collision_minus_le {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (Cminus (N / d) +
          ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)) / (N / d)) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsample := mean_window_collision_minus_le (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1))
    (d * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hbound : (intervalCollisionCountMinus ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1)) : ℝ) ≤
      intervalCollisionCountMinus ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
        ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)) := by
    exact_mod_cast intervalCollisionCountMinus_extend ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ (L + 1)
  refine hsample.trans ?_
  calc
    _ ≤ (L : ℝ) * (d * ((1 + 4 * Q / N) / N)) *
        (intervalCollisionCountMinus ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
          ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      unfold Cminus
      field_simp

theorem Cminus_le_two_logb {u : ℝ} (hu : 1 ≤ u) : Cminus u ≤ 2 * logb 2 (2 * u) := by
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
  have hpairs : (intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) ≤
      ((⌊2 * u⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) * Nat.log 2 ⌊2 * u⌋₊ := by
    exact_mod_cast intervalCollisionCountMinus_le ⌊u⌋₊ ⌊2 * u⌋₊
  unfold Cminus
  apply (div_le_iff₀ hu0).mpr
  have hm := mul_le_mul hsize hlog (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * u)
  nlinarith

theorem shifted_source_fiber_card_minus (m L h : ℕ) :
    ((Icc 1 L).filter fun j => hMinus (m + j) = h).card =
      ((Ioc m (m + L)).filter fun q => hMinus q = h).card := by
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

theorem source_window_factorial_minus_le (m L x0 ell : ℕ) :
    (∑ x ∈ Ioc x0 ell,
      (((Ioc m (m + L)).filter fun q => hMinus q = m + x).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => hMinus q = m + x).card : ℝ) - 1)) ≤
      2 * intervalCollisionCountMinus m (m + L) := by
  have hnat := fiber_ordered_pairs_le (Ioc m (m + L)) (Ioc (x0 + m) (ell + m)) hMinus
  rw [ordered_collision_card_finset_minus] at hnat
  have hr : (∑ h ∈ Ioc (x0 + m) (ell + m),
      (((Ioc m (m + L)).filter fun q => hMinus q = h).card : ℝ) *
        ((((Ioc m (m + L)).filter fun q => hMinus q = h).card : ℝ) - 1)) ≤
      2 * intervalCollisionCountMinus m (m + L) := by
    simp_rw [nat_factorial_two_cast]
    exact_mod_cast hnat
  rw [← sum_Ioc_shift (fun h =>
    (((Ioc m (m + L)).filter fun q => hMinus q = h).card : ℝ) *
      ((((Ioc m (m + L)).filter fun q => hMinus q = h).card : ℝ) - 1)) x0 ell m] at hr
  simpa only [Nat.add_comm m] using hr

/-- Hypothetical reading values may be chosen arbitrarily for all sources. -/
theorem hits_minus_target_list_le_read_length {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (x0 ell L s k : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (y : Fin k → ℕ)
    (a : Fin (ds.card * (ell - x0))) :
    ReadField.hits (fun i : Fin k => minusTargetList ds x0 ell L s κ retained i.val (y i)) a ≤ L := by
  let c := (cellsEncoding ds x0 ell).symm a
  have hd : c.val.1 ∈ ds := (mem_product.mp c.property).1
  apply hits_le_read_length_of_sources _ a (hpos _ hd)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, ht, _⟩ := mem_raw_minus_target_list_iff.mp hraw
  exact ⟨j, hj1, hjL, ht⟩

/-- The same position argument for the actual arithmetic minus lists. -/
theorem hits_minus_arith_list_le_read_length {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (x0 ell L s n k : ℕ)
    (retained : ℕ → Prop) (a : Fin (ds.card * (ell - x0))) :
    ReadField.hits (fun i : Fin k => minusArithSourceList ds x0 ell L s n retained i.val) a ≤ L := by
  let c := (cellsEncoding ds x0 ell).symm a
  have hd : c.val.1 ∈ ds := (mem_product.mp c.property).1
  apply hits_le_read_length_of_sources _ a (hpos _ hd)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, ht, _⟩ := mem_raw_minus_arith_list_iff.mp hraw
  exact ⟨j, hj1, hjL, ht⟩

namespace MinusArray

open PaperParameter PaperArray

theorem full_arith_list_hits_eq (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (a : Fin (J Y η)) :
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
    ReadField.hits (fullArithList Y η s n) a =
      ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
        fun q => hMinus q = coverIndex c.1 n + c.2).card := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (x0 Y) (ell Y) := hc.2
  change ReadField.hits (fullArithList Y η s n) a =
    ((Ioc (coverIndex c.val.1 n) (coverIndex c.val.1 n + LPrime Y)).filter
      fun q => hMinus q = coverIndex c.val.1 n + c.val.2).card
  rw [← shifted_source_fiber_card_minus]
  symm
  unfold ReadField.hits
  let sourceSet := (Icc 1 (LPrime Y)).filter
    fun j => hMinus (coverIndex c.val.1 n + j) = coverIndex c.val.1 n + c.val.2
  have ht (j : ℕ) (hj : j ∈ sourceSet) : sourceShift c.val.1 s.val j < k Y :=
    (source_shift_lt (dilations_pos hd) (dilations_le hd)
      (mem_Icc.mp (mem_filter.mp hj).1).2 s.val).trans_le (Nat.le_succ _)
  apply card_bij (fun j hj => (⟨sourceShift c.val.1 s.val j, ht j hj⟩ : Fin (k Y)))
  · intro j hj
    have hj' := mem_filter.mp hj
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_minus_arith_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj'.1).1, (mem_Icc.mp hj'.1).2, rfl, hj'.2⟩
  · intro j hj j' hj' heq
    exact source_shift_injective (dilations_pos hd) s.val (congrArg Fin.val heq)
  · intro i hi
    have hraw := (mem_encode_list_iff _ a).mp (mem_filter.mp hi).2
    obtain ⟨_, _, _, _, j, hj1, hjL, htj, hland⟩ := mem_raw_minus_arith_list_iff.mp hraw
    refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL⟩, hland⟩, ?_⟩
    exact Fin.ext htj

theorem full_arith_list_pair_statistic_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList Y η s n) ≤
      2 * ∑ d ∈ words Y η,
        (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
  let f : ℕ × ℕ → ℝ := fun c =>
    (((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => hMinus q = coverIndex c.1 n + c.2).card : ℝ) *
    ((((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => hMinus q = coverIndex c.1 n + c.2).card : ℝ) - 1)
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
        2 * (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
      exact sum_le_sum (fun d hd => source_window_factorial_minus_le (coverIndex d n)
        (LPrime Y) (x0 Y) (ell Y))
    _ = _ := (mul_sum _ _ _).symm

def dilationCollisionMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, Cminus (N Y / d)) / M Y η

def collisionMean (Y : ℝ) : ℝ := dilationCollisionMean Y (1 / 2)

theorem collisionMean_eq (Y : ℝ) :
    collisionMean Y = (∑ d ∈ fullWords Y, Cminus (N Y / d)) / (fullWords Y).card := by
  simp only [collisionMean, dilationCollisionMean, M, words_half_eq_full]

theorem full_arith_list_card_sum_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k Y), (fullArithList Y η s n i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
      exact sum_le_sum (fun i hi => card_minus_arith_source_list_le _ _ _ _ _ _ _ _)
    _ = ∑ t ∈ range (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val t).card :=
      Fin.sum_univ_eq_sum_range
        (fun t : ℕ => (shiftIncidences (words Y η) (LPrime Y) s.val t).card) (k Y)
    _ ≤ _ := sum_shift_incidences_le (words Y η) (range (k Y)) (LPrime Y) s.val

theorem arith_list_subset_full (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) :
    arithList Y η gut s n i ⊆ fullArithList Y η s n i := by
  unfold arithList
  rw [minus_arith_source_list_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

theorem model_lists_path_card_sum_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    (∑ i : Fin (k Y), (modelListsPath Y η gut s nz i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i hi
      unfold modelListsPath list
      rw [card_minus_target_list]
      exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem kernel_field_ptwo_eq (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelListsPath Y η gut s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [kernel_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

theorem list_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) (a : Fin (J Y η)) :
    ReadField.hits (fun i => list Y η gut s i (y i)) a ≤ LPrime Y :=
  hits_minus_target_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ y a

theorem model_lists_path_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) (a : Fin (J Y η)) :
    ReadField.hits (modelListsPath Y η gut s nz) a ≤ LPrime Y :=
  list_hits_le_read_length Y η gut s _ a

theorem arith_list_hits_le_read_length (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (a : Fin (J Y η)) :
    ReadField.hits (arithList Y η gut s n) a ≤ LPrime Y :=
  hits_minus_arith_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ a

theorem full_arith_list_hits_le_read_length (Y η : ℝ) (s : Fin (Q Y))
    (n : ℕ) (a : Fin (J Y η)) :
    ReadField.hits (fullArithList Y η s n) a ≤ LPrime Y :=
  hits_minus_arith_list_le_read_length (fun _ hd => dilations_pos hd) _ _ _ _ _ _ _ a

theorem hypothetical_list_card_sum_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    (∑ i : Fin (k Y), (list Y η gut s i (y i)).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) i.val := by
      apply sum_le_sum
      intro i _
      unfold list
      rw [card_minus_target_list]
      exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
    _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
        (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val _

theorem hypothetical_list_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    pairStatistic (fun i => list Y η gut s i (y i)) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _ (list_hits_le_read_length Y η gut s y)
    (hypothetical_list_card_sum_le Y η gut s y)

theorem model_lists_path_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    pairStatistic (modelListsPath Y η gut s nz) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (model_lists_path_hits_le_read_length Y η gut s nz)
    (model_lists_path_card_sum_le Y η gut s nz)

theorem full_arith_list_pair_statistic_le_read_length (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (fullArithList Y η s n) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (full_arith_list_hits_le_read_length Y η s n)
    (full_arith_list_card_sum_le Y η s n)

theorem arith_list_pair_statistic_le_read_length (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList Y η gut s n) ≤ (LPrime Y : ℝ) * I Y η :=
  (pairStatistic_mono (arith_list_subset_full Y η gut s n)).trans
    (full_arith_list_pair_statistic_le_read_length Y η s n)

theorem model_coupling_pair_comparison (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => pairStatistic (modelListsPath Y η gut s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η gut s n)) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  let R : ℝ := (LPrime Y : ℝ) * I Y η
  have hR : 0 ≤ R := by positivity
  have hh := K.law.mean_global_error_bounded
    (fun nz => pairStatistic (modelListsPath Y η gut s nz))
    (fun nz => pairStatistic (arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) R
    (fun _ => pairStatistic_nonneg _) (model_lists_path_pair_statistic_le_read_length Y η gut s)
    (fun _ => pairStatistic_nonneg _) (fun nz => arith_list_pair_statistic_le_read_length Y η gut s nz.1)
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
    (fun _ => pairStatistic_nonneg _) (arith_list_pair_statistic_le_read_length Y η gut s)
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
          (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) := by
  change (kernelField Y η (goodClass Y) K).Ptwo ≤ _
  rw [kernel_field_ptwo_eq]
  have hbound (s : Fin (Q Y)) :
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η (goodClass Y) s n)) ≤
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ)) := by
    exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      ((pairStatistic_mono (arith_list_subset_full Y η (goodClass Y) s n)).trans
        (full_arith_list_pair_statistic_le Y η s n)) (sample_weight_nonneg Y s n))
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
          (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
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
        _ = ((LPrime Y : ℝ) * I Y η) *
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

theorem sourceSample_pair_transfer (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ d ∈ words Y η,
        (intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ d ∈ words Y η, (Cminus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ d ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        intervalCollisionCountMinus (coverIndex d n) (coverIndex d n + LPrime Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * ∑ d ∈ words Y η,
        (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (Cminus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sample_window_collision_minus_le (Q_pos Y) hN
        (dilations_pos hd) (LPrime Y))
    _ = _ := by rw [← mul_sum]; ring

theorem kernel_field_ptwo_transfer_finite (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ d ∈ words Y η, (Cminus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y))) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) :=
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
      2 * (1 + 4 * Q Y / N Y) *
        (dilationCollisionMean Y η + PaperArray.collisionBoundaryMean Y η) +
          PaperArray.pairCouplingErrorSharp Y := by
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
  unfold dilationCollisionMean collisionBoundaryMean pairCouplingErrorSharp I
  rw [sum_add_distrib]
  push_cast
  field_simp
  <;> ring

#print axioms kernel_field_ptwo_transfer_normalized
#print axioms model_lists_path_pair_statistic_le_read_length
#print axioms arith_list_pair_statistic_le_read_length

end MinusArray
#print axioms earlier_collision_displacement_minus
#print axioms intervalCollisionCountMinus_extend
#print axioms sample_window_collision_minus_le
end LambertDigits.Arithmetic.Model
