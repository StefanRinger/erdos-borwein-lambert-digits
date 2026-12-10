import LambertDigits.Binary.ProxyPairDistance
import LambertDigits.Poisson.Hits.PairsSymmetry
import LambertDigits.Arithmetic.Model.CollisionTransferSharp

/-! # Actual finite-class source pairs in the original two-stage sample

The finite Fubini and source-atom arguments apply to the integer height
`n-t*omega(n)` and an arbitrary fixed source predicate. The boundary
factor t is proved using `LambertDigits.Binary.ProxyDistantPairs.earlier_collision_card_le`.
The source sample, its weights, and the factor two remain literal.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.ProxySourcePairTransfer
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray ProxyPairDistance

def classIntervalPairs (t : ℕ) (P : ℕ → Prop) (a b : ℕ) : ℕ :=
  (classPairs t P (Ioc a b)).card

theorem classPairs_card_sum (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) :
    (classPairs t P S).card = ∑ q ∈ S,
      (S.filter fun p => p < q ∧ proxyHeight 1 t p = proxyHeight 1 t q ∧ P p ∧ P q).card := by
  simp only [classPairs, card_filter, sum_product]
  rw [sum_comm]

theorem earlier_class_partner_le (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (U q : ℕ)
    (hq : 1 ≤ q) (hqU : q ≤ U) :
    (S.filter fun p => p < q ∧ proxyHeight 1 t p = proxyHeight 1 t q ∧ P p ∧ P q).card ≤
      t * Nat.log 2 U := by
  refine (card_le_card ?_).trans (ProxyDistantPairs.earlier_collision_card_le t S U q hq hqU)
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
    (mem_filter.mp hp).2.2.1⟩

theorem classIntervalPairs_le (t : ℕ) (P : ℕ → Prop) (a b : ℕ) :
    classIntervalPairs t P a b ≤ (b - a) * (t * Nat.log 2 b) := by
  rw [classIntervalPairs, classPairs_card_sum]
  calc
    _ ≤ ∑ q ∈ Ioc a b, t * Nat.log 2 b := by
      exact sum_le_sum (fun q hq => earlier_class_partner_le t P (Ioc a b) b q
        (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2)
    _ = _ := by simp

theorem classIntervalPairs_extend (t : ℕ) (P : ℕ → Prop) (a b B : ℕ) :
    classIntervalPairs t P a (b + B) ≤ classIntervalPairs t P a b +
      B * (t * Nat.log 2 (b + B)) := by
  let newPairs := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    fun p => p.1 < p.2 ∧ proxyHeight 1 t p.1 = proxyHeight 1 t p.2 ∧ P p.1 ∧ P p.2
  have hsub : classPairs t P (Ioc a (b + B)) ⊆ classPairs t P (Ioc a b) ∪ newPairs := by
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
  have hnew : newPairs.card ≤ B * (t * Nat.log 2 (b + B)) := by
    have he : newPairs.card = ∑ q ∈ Ioc b (b + B),
        ((Ioc a (b + B)).filter fun p => p < q ∧
          proxyHeight 1 t p = proxyHeight 1 t q ∧ P p ∧ P q).card := by
      simp only [newPairs, card_filter, sum_product]
      rw [sum_comm]
    rw [he]
    calc
      _ ≤ ∑ q ∈ Ioc b (b + B), t * Nat.log 2 (b + B) := by
        exact sum_le_sum (fun q hq => earlier_class_partner_le t P (Ioc a (b + B))
          (b + B) q (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2)
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

theorem class_ordered_pairs_factor_two (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) :
    (S.offDiag.filter fun p =>
      proxyHeight 1 t p.1 = proxyHeight 1 t p.2 ∧ P p.1 ∧ P p.2).card =
        2 * (classPairs t P S).card := by
  have hh := LambertDigits.Poisson.Hits.symmetric_source_pairs_factor_two S
    (fun p q => proxyHeight 1 t p = proxyHeight 1 t q ∧ P p ∧ P q)
    (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
  unfold classPairs
  convert hh using 1 <;> congr

theorem class_factorial_hits_le (t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (H : Finset ℤ) :
    (∑ h ∈ H,
      (((S.filter fun n => proxyHeight 1 t n = h ∧ P n).card : ℝ) *
        (((S.filter fun n => proxyHeight 1 t n = h ∧ P n).card : ℝ) - 1))) ≤
      2 * (classPairs t P S).card := by
  let T := S.filter P
  have hord : (T.offDiag.filter fun p => proxyHeight 1 t p.1 = proxyHeight 1 t p.2).card =
      2 * (classPairs t P S).card := by
    rw [← class_ordered_pairs_factor_two]
    congr 1
    ext p
    simp only [T, mem_filter, mem_offDiag]
    tauto
  have hfiber (h : ℤ) : T.filter (fun n => proxyHeight 1 t n = h) =
      S.filter (fun n => proxyHeight 1 t n = h ∧ P n) := by
    ext n
    simp only [T, mem_filter]
    tauto
  have hn := fiber_ordered_pairs_le T H (proxyHeight 1 t)
  rw [hord] at hn
  simp_rw [hfiber] at hn
  simp_rw [nat_factorial_two_cast]
  exact_mod_cast hn

theorem source_window_factorial_class_le (t : ℕ) (P : ℕ → Prop)
    (m L x₀ ell : ℕ) :
    (∑ x ∈ Ioc x₀ ell,
      (((Ioc m (m + L)).filter fun n => proxyHeight 1 t n = (m : ℤ) + x ∧ P n).card : ℝ) *
        ((((Ioc m (m + L)).filter fun n => proxyHeight 1 t n = (m : ℤ) + x ∧ P n).card : ℝ) - 1)) ≤
      2 * (classIntervalPairs t P m (m + L) : ℝ) := by
  have hinj : ∀ x ∈ Ioc x₀ ell, ∀ y ∈ Ioc x₀ ell,
      (m : ℤ) + x = (m : ℤ) + y → x = y := by
    intro x hx y hy he
    exact_mod_cast add_left_cancel he
  have hh := class_factorial_hits_le t P (Ioc m (m + L))
    ((Ioc x₀ ell).image (fun x : ℕ => (m : ℤ) + (x : ℤ)))
  rw [sum_image hinj] at hh
  exact hh

theorem mean_window_classPairs_le (t : ℕ) (P : ℕ → Prop)
    (S : Finset ℕ) (position : ℕ → ℕ) (weight : ℕ → ℝ)
    (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β) :
    (∑ n ∈ S, weight n * classIntervalPairs t P (position n) (position n + L)) ≤
      (L : ℝ) * β * classIntervalPairs t P a b := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      classPairs t P (Ioc (position n) (position n + L)) =
        (classPairs t P (Ioc a b)).filter
          (fun p => position n < p.1 ∧ p.2 ≤ position n + L) := by
    ext p
    have hbounds := hwindow n hn
    constructor
    · intro hp
      obtain ⟨hpS, hpq, he, hP, hP'⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpS
      obtain ⟨hp10, hp11⟩ := mem_Ioc.mp hp1
      obtain ⟨hp20, hp21⟩ := mem_Ioc.mp hp2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hbounds.1 hp10, hp11.trans hbounds.2⟩,
          mem_Ioc.mpr ⟨lt_of_le_of_lt hbounds.1 hp20, hp21.trans hbounds.2⟩⟩,
          hpq, he, hP, hP'⟩, hp10, hp21⟩
    · intro hp
      obtain ⟨hpGlob, hp10, hp21⟩ := mem_filter.mp hp
      obtain ⟨_, hpq, he, hP, hP'⟩ := mem_filter.mp hpGlob
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨hp10, hpq.le.trans hp21⟩,
          mem_Ioc.mpr ⟨hp10.trans hpq, hp21⟩⟩, hpq, he, hP, hP'⟩
  calc
    _ = ∑ n ∈ S, weight n * ∑ p ∈ classPairs t P (Ioc a b),
        if position n < p.1 ∧ p.2 ≤ position n + L then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [classIntervalPairs, hpairs n hn]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ classPairs t P (Ioc a b), ∑ n ∈ S,
        weight n * if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ classPairs t P (Ioc a b), (L : ℝ) * β := by
      apply sum_le_sum
      intro p hp
      exact pair_read_mass_le S position weight L p.1 p.2 β hβ hw hatom
        (mem_filter.mp hp).2.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul, classIntervalPairs]; ring

theorem sample_window_classPairs_le (t : ℕ) (P : ℕ → Prop) {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      classIntervalPairs t P (coverIndex d n) (coverIndex d n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (classCollisionMean t P (N / d) + (t : ℝ) * collisionBoundary (N / d) L) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := mean_window_classPairs_le t P (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1))
    (d * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hb : (classIntervalPairs t P ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1)) : ℝ) ≤
      classIntervalPairs t P ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
        ((L + 1 : ℕ) : ℝ) * ((t : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1))) := by
    exact_mod_cast classIntervalPairs_extend t P ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ (L + 1)
  refine hs.trans ?_
  calc
    _ ≤ (L : ℝ) * (d * ((1 + 4 * Q / N) / N)) *
        (classIntervalPairs t P ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
          ((L + 1 : ℕ) : ℝ) * ((t : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      unfold classCollisionMean classIntervalPairs sample collisionBoundary
      field_simp <;> ring

theorem class_source_pair_transfer (t : ℕ) (P : ℕ → Prop)
    (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ d ∈ words Y η,
        (classIntervalPairs t P (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ d ∈ words Y η,
          (classCollisionMean t P (N Y / d) + (t : ℝ) * collisionBoundary (N Y / d) (LPrime Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ d ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        classIntervalPairs t P (coverIndex d n) (coverIndex d n + LPrime Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * ∑ d ∈ words Y η,
        (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (classCollisionMean t P (N Y / d) + (t : ℝ) * collisionBoundary (N Y / d) (LPrime Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sample_window_classPairs_le t P (Q_pos Y) hN
        (dilations_pos hd) (LPrime Y))
    _ = _ := by rw [← mul_sum]; ring

#print axioms class_factorial_hits_le
#print axioms sample_window_classPairs_le
#print axioms class_source_pair_transfer

end LambertDigits.Binary.ProxySourcePairTransfer
