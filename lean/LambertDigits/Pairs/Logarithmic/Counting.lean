import LambertDigits.Pairs.Logarithmic.Definitions
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # Exact counting steps for Corollary

The pair count is cumulative. `Q` counts only cross pairs at a dyadic
source boundary. `D` is the already defined singleton loss above the
height bound. No literature parameter is used.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Logarithmic

/-- Pairs with earlier source at most a and later source above a. -/
def crossingPairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 a) ×ˢ (Ioc a b)).filter
    (fun p => p.1 < p.2 ∧ LambertDigits.Arithmetic.Model.hPlus p.1 = LambertDigits.Arithmetic.Model.hPlus p.2)

/-- The nonnegative cross boundary in the dyadic increment identity. -/
def Q (u : ℝ) : ℕ := (crossingPairs ⌊u⌋₊ ⌊2 * u⌋₊).card

theorem N2_eq_collisionPairs (x : ℝ) :
    N2 x = (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 ⌊x⌋₊)).card := rfl

/-- Disjoint decomposition by the two sources, without a height cutoff. -/
theorem pairCount_decomposition {a b : ℕ} (hab : a ≤ b) :
    (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 b)).card =
      (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 a)).card +
        LambertDigits.Arithmetic.Model.intervalCollisionCount a b + (crossingPairs a b).card := by
  have hsets : LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 b) =
      (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 a) ∪
        LambertDigits.Arithmetic.Model.collisionPairs (Ioc a b)) ∪ crossingPairs a b := by
    ext p
    simp only [LambertDigits.Arithmetic.Model.collisionPairs, crossingPairs, mem_union, mem_filter,
      mem_product, mem_Icc, mem_Ioc]
    omega
  have hd₁ : Disjoint (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 a))
      (LambertDigits.Arithmetic.Model.collisionPairs (Ioc a b)) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [LambertDigits.Arithmetic.Model.collisionPairs, mem_filter, mem_product, mem_Icc, mem_Ioc] at hp hq
    omega
  have hd₂ : Disjoint (LambertDigits.Arithmetic.Model.collisionPairs (Icc 1 a) ∪
      LambertDigits.Arithmetic.Model.collisionPairs (Ioc a b)) (crossingPairs a b) := by
    apply disjoint_left.mpr
    intro p hp hq
    rcases mem_union.mp hp with hp | hp
    · simp only [LambertDigits.Arithmetic.Model.collisionPairs, crossingPairs, mem_filter,
        mem_product, mem_Icc, mem_Ioc] at hp hq
      omega
    · simp only [LambertDigits.Arithmetic.Model.collisionPairs, crossingPairs, mem_filter,
        mem_product, mem_Icc, mem_Ioc] at hp hq
      omega
  rw [hsets, card_union_of_disjoint hd₂, card_union_of_disjoint hd₁]
  rfl

/-- A cross pair lies in a rectangle with two logarithmically short sides. -/
theorem crossingPairs_card_le (a b : ℕ) :
    (crossingPairs a b).card ≤ (Nat.log 2 a) ^ 2 := by
  let L := Nat.log 2 a
  have hsub : crossingPairs a b ⊆ (Ioc (a - L) a) ×ˢ (Ioc a (a + L)) := by
    intro p hp
    obtain ⟨hmem, hpq, heq⟩ := mem_filter.mp hp
    obtain ⟨hp, hq⟩ := mem_product.mp hmem
    obtain ⟨hp1, hpa⟩ := mem_Icc.mp hp
    obtain ⟨haq, hqb⟩ := mem_Ioc.mp hq
    have hgap := LambertDigits.Arithmetic.Model.earlier_collision_displacement hp1 hpa heq
    apply mem_product.mpr
    exact ⟨mem_Ioc.mpr ⟨by dsimp only [L]; omega, hpa⟩,
      mem_Ioc.mpr ⟨haq, by dsimp only [L]; omega⟩⟩
  have hleft : (Ioc (a - L) a).card ≤ L := by
    simp only [Nat.card_Ioc]
    omega
  calc
    (crossingPairs a b).card ≤ ((Ioc (a - L) a) ×ˢ (Ioc a (a + L))).card :=
      card_le_card hsub
    _ = (Ioc (a - L) a).card * L := by simp
    _ ≤ L * L := Nat.mul_le_mul_right L hleft
    _ = (Nat.log 2 a) ^ 2 := by simp only [L, pow_two]

theorem Q_le_natLog_sq (u : ℝ) : Q u ≤ (Nat.log 2 ⌊u⌋₊) ^ 2 :=
  crossingPairs_card_le _ _

theorem N2_dyadic_decomposition {u : ℝ} (hu : 0 ≤ u) :
    N2 (2 * u) = N2 u +
      LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ + Q u := by
  exact pairCount_decomposition (Nat.floor_mono (by linarith : u ≤ 2 * u))

/-- Exact identity (Z2), including the sign of the cross boundary. -/
theorem N2_increment_eq {u : ℝ} (hu : 0 < u) :
    (N2 (2 * u) : ℝ) - (N2 u : ℝ) = u * LambertDigits.Arithmetic.Model.Cplus u + (Q u : ℝ) := by
  have hcount : (N2 (2 * u) : ℝ) = (N2 u : ℝ) +
      (LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) + (Q u : ℝ) := by
    exact_mod_cast N2_dyadic_decomposition hu.le
  have hc : u * LambertDigits.Arithmetic.Model.Cplus u =
      (LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) := by
    unfold LambertDigits.Arithmetic.Model.Cplus
    field_simp [hu.ne']
  linarith

/-- The one-sided comparison needed for the cumulative lower bound. -/
theorem collision_window_le_increment {u : ℝ} (hu : 0 < u) :
    u * LambertDigits.Arithmetic.Model.Cplus u ≤ (N2 (2 * u) : ℝ) - (N2 u : ℝ) := by
  rw [N2_increment_eq hu]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Every inner dyadic scale is bounded by the same outer cumulative
increment. This asserts no lower collision bound at an individual scale. -/
theorem collision_window_le_outer_increment {Y u b : ℝ}
    (hY : 0 < Y) (hYu : Y ≤ u) (hub : 2 * u ≤ b) :
    Y * LambertDigits.Arithmetic.Model.Cplus u ≤ (N2 b : ℝ) - (N2 Y : ℝ) := by
  have hu : 0 < u := hY.trans_le hYu
  have hlow : (N2 Y : ℝ) ≤ (N2 u : ℝ) := by exact_mod_cast N2_mono hYu
  have hhigh : (N2 (2 * u) : ℝ) ≤ (N2 b : ℝ) := by exact_mod_cast N2_mono hub
  calc
    Y * LambertDigits.Arithmetic.Model.Cplus u ≤ u * LambertDigits.Arithmetic.Model.Cplus u :=
      mul_le_mul_of_nonneg_right hYu (LambertDigits.Arithmetic.Model.Cplus_nonneg hu.le)
    _ ≤ (N2 (2 * u) : ℝ) - (N2 u : ℝ) := collision_window_le_increment hu
    _ ≤ (N2 b : ℝ) - (N2 Y : ℝ) := by linarith

/-- A real logarithmic bound holds even without the additional unit boundary term. -/
theorem Q_le_logb_sq {u : ℝ} (hu : 1 ≤ u) :
    (Q u : ℝ) ≤ (Real.logb 2 u) ^ 2 := by
  have hfloor1 : 1 ≤ ⌊u⌋₊ := by simpa using Nat.floor_mono hu
  have hfloorpos : (0 : ℝ) < ⌊u⌋₊ := by
    exact_mod_cast (show 0 < ⌊u⌋₊ by omega)
  have hlog : (Nat.log 2 ⌊u⌋₊ : ℝ) ≤ Real.logb 2 u :=
    (Real.natLog_le_logb ⌊u⌋₊ 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hfloorpos (Nat.floor_le (by linarith)))
  have hnat : (Q u : ℝ) ≤ (Nat.log 2 ⌊u⌋₊ : ℝ) ^ 2 := by
    exact_mod_cast Q_le_natLog_sq u
  have hnonneg : (0 : ℝ) ≤ Nat.log 2 ⌊u⌋₊ := Nat.cast_nonneg _
  nlinarith

theorem Q_paper_bound {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (Q u : ℝ) ∧ (Q u : ℝ) ≤ (Real.logb 2 u + 1) ^ 2 := by
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hu
  exact ⟨Nat.cast_nonneg _, (Q_le_logb_sq hu).trans (by nlinarith)⟩

/-- A positive source lies in a singleton fiber exactly when it has
no other positive partner. The partner is unrestricted. -/
theorem Hplus_at_source_eq_one_iff {n : ℕ} (hn : 1 ≤ n) :
    LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1 ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ LambertDigits.Arithmetic.Model.hPlus m = LambertDigits.Arithmetic.Model.hPlus n := by
  let s := (Icc 1 (LambertDigits.Arithmetic.Model.hPlus n)).filter
    (fun m => LambertDigits.Arithmetic.Model.hPlus m = LambertDigits.Arithmetic.Model.hPlus n)
  have hnmem : n ∈ s :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, LambertDigits.Arithmetic.Model.source_le_height n⟩, rfl⟩
  constructor
  · intro hcard hm
    obtain ⟨m, hm, hmn, heq⟩ := hm
    have hmmem : m ∈ s := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hm, ?_⟩, heq⟩
      simpa only [heq] using LambertDigits.Arithmetic.Model.source_le_height m
    have hc : s.card ≤ 1 := hcard.le
    exact hmn (card_le_one.mp hc m hmmem n hnmem)
  · intro hno
    have hs : s = {n} := by
      ext m
      constructor
      · intro hm
        have hh := mem_filter.mp hm
        have hmpos := (mem_Icc.mp hh.1).1
        have heq : m = n := by
          by_contra hne
          exact hno ⟨m, hmpos, hne, hh.2⟩
        exact mem_singleton.mpr heq
      · intro hm
        have heq := mem_singleton.mp hm
        simpa only [heq] using hnmem
    change s.card = 1
    rw [hs, card_singleton]

/-- The height map is a bijection between inner singleton sources
and singleton heights. -/
theorem singleton_height_card (N : ℕ) :
    ((Icc 1 N).filter (fun n => LambertDigits.Arithmetic.Model.hPlus n ≤ N ∧
      LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1)).card =
    ((Icc 1 N).filter (fun m => LambertDigits.Arithmetic.Model.Hplus m = 1)).card := by
  apply card_bij (fun n _ => LambertDigits.Arithmetic.Model.hPlus n)
  · intro n hn
    obtain ⟨hnN, hheight, hsingle⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hnN).1.trans (LambertDigits.Arithmetic.Model.source_le_height n), hheight⟩, hsingle⟩
  · intro n hn m hm heq
    have hnpos := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hmpos := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hsingle := (mem_filter.mp hn).2.2
    by_contra hne
    exact (Hplus_at_source_eq_one_iff hnpos).mp hsingle
      ⟨m, hmpos, Ne.symm hne, heq.symm⟩
  · intro m hm
    obtain ⟨hmN, hmone⟩ := mem_filter.mp hm
    have hpos : 0 < ((Icc 1 m).filter (fun n => LambertDigits.Arithmetic.Model.hPlus n = m)).card := by
      change 0 < LambertDigits.Arithmetic.Model.Hplus m
      omega
    obtain ⟨n, hn⟩ := card_pos.mp hpos
    obtain ⟨hnm, heq⟩ := mem_filter.mp hn
    refine ⟨n, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hnm).1, (mem_Icc.mp hnm).2.trans (mem_Icc.mp hmN).2⟩,
      ?_, ?_⟩, heq⟩
    · simpa only [heq] using (mem_Icc.mp hmN).2
    · simpa only [heq] using hmone

/-- The exact source balance (Z1), without asymptotic error notation. -/
theorem N1_add_S1_add_D {x : ℝ} (hx : 0 ≤ x) :
    N1 x + Sk 1 x + D x = ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  let p : ℕ → Prop := fun n =>
    ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ LambertDigits.Arithmetic.Model.hPlus m = LambertDigits.Arithmetic.Model.hPlus n
  let s := (Icc 1 N).filter (fun n => LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1)
  have hsingle : (Icc 1 N).filter (fun n => ¬p n) = s := by
    ext n
    simp only [s, mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      exact ⟨hn, (Hplus_at_source_eq_one_iff (mem_Icc.mp hn).1).mpr hp⟩
    · rintro ⟨hn, hs⟩
      exact ⟨hn, (Hplus_at_source_eq_one_iff (mem_Icc.mp hn).1).mp hs⟩
  have htotal : N1 x + s.card = N := by
    have h := card_filter_add_card_filter_not (s := Icc 1 N) p
    rw [hsingle] at h
    simpa only [N1, LambertDigits.Arithmetic.Model.prefixCount, p, N, Nat.card_Icc,
      Nat.add_sub_cancel_right] using h
  have hinner : (s.filter (fun n => LambertDigits.Arithmetic.Model.hPlus n ≤ N)).card = Sk 1 x := by
    have heq : s.filter (fun n => LambertDigits.Arithmetic.Model.hPlus n ≤ N) =
        (Icc 1 N).filter (fun n => LambertDigits.Arithmetic.Model.hPlus n ≤ N ∧
          LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1) := by
      ext n
      simp only [s, mem_filter]
      tauto
    rw [heq, singleton_height_card]
    unfold Sk LambertDigits.Arithmetic.Model.prefixCount
    congr 1
    ext m
    simp [N]
  have houter : (s.filter (fun n => ¬ LambertDigits.Arithmetic.Model.hPlus n ≤ N)).card = D x := by
    unfold D LambertDigits.Arithmetic.Model.prefixCount
    congr 1
    ext n
    simp only [s, N, mem_filter, not_le, Nat.floor_lt hx]
    tauto
  have hsplit := card_filter_add_card_filter_not (s := s)
    (fun n => LambertDigits.Arithmetic.Model.hPlus n ≤ N)
  rw [hinner, houter] at hsplit
  omega

/-- The form with a negative singleton boundary, as corrected in the independent review. -/
theorem N1_eq_floor_sub_S1_sub_D {x : ℝ} (hx : 0 ≤ x) :
    (N1 x : ℝ) = (⌊x⌋₊ : ℝ) - (Sk 1 x : ℝ) - (D x : ℝ) := by
  have hsum : (N1 x : ℝ) + (Sk 1 x : ℝ) + (D x : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast N1_add_S1_add_D hx
  linarith

/-- Exterior singleton sources are part of the logarithmic source boundary. -/
theorem D_le_natLog {x : ℝ} (hx : 0 ≤ x) : D x ≤ Nat.log 2 ⌊x⌋₊ := by
  letI : DecidablePred (fun n : ℕ => x < (LambertDigits.Arithmetic.Model.hPlus n : ℝ) ∧
      LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1) :=
    fun _ => Classical.propDecidable _
  have hsub : ((Icc 1 ⌊x⌋₊).filter
      (fun n => x < (LambertDigits.Arithmetic.Model.hPlus n : ℝ) ∧
        LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1)) ⊆
        Ioc (⌊x⌋₊ - Nat.log 2 ⌊x⌋₊) ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hnN, houter, hsingle⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnN
    have hheight : ⌊x⌋₊ < LambertDigits.Arithmetic.Model.hPlus n := (Nat.floor_lt hx).mpr houter
    have hlog := (LambertDigits.Arithmetic.Model.omega_le_natLog (by omega : n ≠ 0)).trans
      (Nat.log_mono_right hnN)
    unfold LambertDigits.Arithmetic.Model.hPlus at hheight
    exact mem_Ioc.mpr ⟨by omega, hnN⟩
  calc
    D x ≤ (Ioc (⌊x⌋₊ - Nat.log 2 ⌊x⌋₊) ⌊x⌋₊).card := card_le_card hsub
    _ ≤ Nat.log 2 ⌊x⌋₊ := by simp only [Nat.card_Ioc]; omega

theorem D_le_logb {x : ℝ} (hx : 1 ≤ x) : (D x : ℝ) ≤ Real.logb 2 x := by
  have hx0 : 0 ≤ x := by linarith
  have hfloor1 : 1 ≤ ⌊x⌋₊ := by simpa using Nat.floor_mono hx
  have hfloorpos : (0 : ℝ) < ⌊x⌋₊ := by
    exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hnat : (D x : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) := by
    exact_mod_cast D_le_natLog hx0
  exact hnat.trans ((Real.natLog_le_logb ⌊x⌋₊ 2).trans
    (Real.logb_le_logb_of_le (by norm_num) hfloorpos (Nat.floor_le hx0)))

theorem D_paper_bound {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (D x : ℝ) ∧ (D x : ℝ) ≤ Real.logb 2 x + 1 :=
  ⟨Nat.cast_nonneg _, (D_le_logb hx).trans (by linarith)⟩

#print axioms pairCount_decomposition
#print axioms crossingPairs_card_le
#print axioms N2_increment_eq
#print axioms collision_window_le_increment
#print axioms collision_window_le_outer_increment
#print axioms Q_paper_bound
#print axioms Hplus_at_source_eq_one_iff
#print axioms singleton_height_card
#print axioms N1_add_S1_add_D
#print axioms N1_eq_floor_sub_S1_sub_D
#print axioms D_paper_bound

end LambertDigits.Pairs.Logarithmic
