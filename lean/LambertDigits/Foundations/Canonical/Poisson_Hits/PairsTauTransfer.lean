import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsMarks

/-!
# Arithmetic source-pair transfer for the tau marks

The boundary comparison in (3.52) holds for the actual height `hTau` and
for each fixed mark. The existing finite source-atom bound is reused.
This component does not assume a marked model field.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The binary tau exponent is at most the binary logarithm of the source. -/
theorem vTau_le_natLog {n : ℕ} (hn : n ≠ 0) :
    LambertDigits.Digits.Laws.vTau n ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.le_of_dvd (LambertDigits.Digits.Laws.tau_pos hn) pow_padicValNat_dvd).trans
    (Nat.card_divisors_le_self n)

/-- An earlier colliding source is at distance at most `log₂ U`. -/
theorem tau_early_collision_distance {p q U : ℕ}
    (hq : 1 ≤ q) (hqU : q ≤ U)
    (heq : LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q) :
    q ≤ p + Nat.log 2 U := by
  have hv := (vTau_le_natLog (by omega : q ≠ 0)).trans (Nat.log_mono_right hqU)
  have hvq := LambertDigits.Digits.Laws.vTau_le_source (by omega : q ≠ 0)
  unfold LambertDigits.Digits.Laws.hTau at heq
  omega

variable (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)

/-- Unordered pairs in the source interval, with the normalization unchanged. -/
def tauIntervalPairs (a b : ℕ) : ℕ :=
  (LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b)).card

theorem tau_pairs_card_sum (S : Finset ℕ) :
    (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).card =
      ∑ q ∈ S, (S.filter fun p => p < q ∧
        LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧
        LambertDigits.Digits.Laws.markU p % 2 ^ R = γ.val.val ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card := by
  simp only [LambertDigits.Sieve.Shared.tauCollisionPairs, card_filter, sum_product]
  rw [sum_comm]

theorem tau_early_partner_le (S : Finset ℕ) (U q : ℕ)
    (hq : 1 ≤ q) (hqU : q ≤ U) :
    (S.filter fun p => p < q ∧ LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧
      LambertDigits.Digits.Laws.markU p % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card ≤ Nat.log 2 U := by
  have hsub : (S.filter fun p => p < q ∧ LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧
      LambertDigits.Digits.Laws.markU p % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val) ⊆ Ico (q - Nat.log 2 U) q := by
    intro p hp
    obtain ⟨_, hpq, heq, _, _⟩ := mem_filter.mp hp
    have hd := tau_early_collision_distance hq hqU heq
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  calc
    _ ≤ (Ico (q - Nat.log 2 U) q).card := card_le_card hsub
    _ ≤ _ := by simp only [Nat.card_Ico]; omega

/-- Uniform partner count, with the same logarithmic constant as in
the unmarked minus case. -/
theorem tau_interval_pairs_le (a b : ℕ) :
    tauIntervalPairs R γ a b ≤ (b - a) * Nat.log 2 b := by
  rw [tauIntervalPairs, tau_pairs_card_sum]
  calc
    _ ≤ ∑ q ∈ Ioc a b, Nat.log 2 b := by
      apply sum_le_sum
      intro q hq
      exact tau_early_partner_le R γ (Ioc a b) b q
        (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2
    _ = _ := by simp

/-- Extending by B sources creates at most `B log₂(b+B)` pairs.
No additional truncation of the heights is imposed. -/
theorem tau_interval_pairs_extend (a b B : ℕ) :
    tauIntervalPairs R γ a (b + B) ≤
      tauIntervalPairs R γ a b + B * Nat.log 2 (b + B) := by
  let neuePaare := ((Ioc a (b + B)) ×ˢ Ioc b (b + B)).filter
    fun p => p.1 < p.2 ∧ LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2 ∧
      LambertDigits.Digits.Laws.markU p.1 % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU p.2 % 2 ^ R = γ.val.val
  have hsub : LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a (b + B)) ⊆
      LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b) ∪ neuePaare := by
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
  have hnew : neuePaare.card ≤ B * Nat.log 2 (b + B) := by
    have heq : neuePaare.card = ∑ q ∈ Ioc b (b + B),
        ((Ioc a (b + B)).filter fun p => p < q ∧
          LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧
          LambertDigits.Digits.Laws.markU p % 2 ^ R = γ.val.val ∧
          LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card := by
      simp only [neuePaare, card_filter, sum_product]
      rw [sum_comm]
    rw [heq]
    calc
      _ ≤ ∑ q ∈ Ioc b (b + B), Nat.log 2 (b + B) := by
        apply sum_le_sum
        intro q hq
        exact tau_early_partner_le R γ (Ioc a (b + B)) (b + B) q
          (by have := (mem_Ioc.mp hq).1; omega) (mem_Ioc.mp hq).2
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

/-- Finite Fubini count: a source pair is read at at most L starting
positions, each with the original atom bound β. -/
theorem tau_window_pair_mean_le (S : Finset ℕ) (position : ℕ → ℕ)
    (gewicht : ℕ → ℝ) (L a b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ gewicht n)
    (hwindow : ∀ n ∈ S, a ≤ position n ∧ position n + L ≤ b)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, gewicht n) ≤ β) :
    (∑ n ∈ S, gewicht n * tauIntervalPairs R γ (position n) (position n + L)) ≤
      (L : ℝ) * β * tauIntervalPairs R γ a b := by
  have hpairs (n : ℕ) (hn : n ∈ S) :
      LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc (position n) (position n + L)) =
        (LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b)).filter
          (fun p => position n < p.1 ∧ p.2 ≤ position n + L) := by
    ext p
    simp only [LambertDigits.Sieve.Shared.tauCollisionPairs, mem_filter, mem_product, mem_Ioc]
    have hbounds := hwindow n hn
    omega
  calc
    _ = ∑ n ∈ S, gewicht n * ∑ p ∈ LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b),
        if position n < p.1 ∧ p.2 ≤ position n + L then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [tauIntervalPairs, hpairs n hn]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b), ∑ n ∈ S,
        gewicht n * if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc a b), (L : ℝ) * β := by
      apply sum_le_sum
      intro p hp
      exact pair_read_mass_le S position gewicht L p.1 p.2 β hβ hw hatom
        (mem_filter.mp hp).2.1
    _ = _ := by simp only [sum_const, nsmul_eq_mul, tauIntervalPairs]; ring

/-- Marked source-pair transfer for the actual two-stage sample.
The boundary costs agree with `LambertDigits.Arithmetic.Model.PaperArray.collisionBoundary`.
-/
theorem tau_sample_window_pairs_le {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (L : ℕ) :
    (∑ n ∈ sample N, pointMass N Q n *
      tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + L)) ≤
      (L : ℝ) * (1 + 4 * Q / N) *
        (LambertDigits.Sieve.Shared.Ctau R γ (N / d) + collisionBoundary (N / d) L) := by
  have hNpos : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsample := tau_window_pair_mean_le R γ (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1))
    (d * ((1 + 4 * Q / N) / N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1, by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hbound : (tauIntervalPairs R γ ⌊N / d⌋₊ (⌊2 * (N / d)⌋₊ + (L + 1)) : ℝ) ≤
      tauIntervalPairs R γ ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
        ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1)) := by
    exact_mod_cast tau_interval_pairs_extend R γ ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ (L + 1)
  refine hsample.trans ?_
  calc
    _ ≤ (L : ℝ) * (d * ((1 + 4 * Q / N) / N)) *
        (tauIntervalPairs R γ ⌊N / d⌋₊ ⌊2 * (N / d)⌋₊ +
          ((L + 1 : ℕ) : ℝ) * Nat.log 2 (⌊2 * (N / d)⌋₊ + (L + 1))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      unfold LambertDigits.Sieve.Shared.Ctau tauIntervalPairs collisionBoundary
      field_simp

/-- Summation over the specified words. The factor two remains explicit
and comes from the source-pair identity established earlier. -/
theorem tau_source_pair_transfer (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ d ∈ words Y η,
        (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ d ∈ words Y η,
          (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ d ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * ∑ d ∈ words Y η,
        (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => tau_sample_window_pairs_le R γ (Q_pos Y) hN
        (dilations_pos hd) (LPrime Y))
    _ = _ := by rw [← mul_sum]; ring

#print axioms vTau_le_natLog
#print axioms tau_interval_pairs_extend
#print axioms tau_sample_window_pairs_le
#print axioms tau_source_pair_transfer

end LambertDigits.Poisson.Hits
