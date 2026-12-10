import LambertDigits.Collision.DistantPairs
import LambertDigits.Collision.ExponentMajorant
import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess

/-!
# Large distances for the actual marked τ collisions

The same majorant independent of u as in the minus
case suffices. The exponent v₂(τ(n)) is bounded by Ω(n); each later source
element has at most log₂N earlier partners of the same height.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

theorem vTau_le_natLog {n : ℕ} (hn : n ≠ 0) : LambertDigits.Digits.Laws.vTau n ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
  calc
    2 ^ LambertDigits.Digits.Laws.vTau n ≤ LambertDigits.Digits.Foundation.BinaryObstruction.tau n :=
      Nat.le_of_dvd (LambertDigits.Digits.Laws.tau_pos hn) pow_padicValNat_dvd
    _ ≤ n := Nat.card_divisors_le_self n

theorem tau_collision_distance_le {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q) : q - p ≤ LambertDigits.Digits.Laws.vTau q := by
  have hpe := LambertDigits.Digits.Laws.vTau_le_source hp
  have hqe := LambertDigits.Digits.Laws.vTau_le_source hq
  unfold LambertDigits.Digits.Laws.hTau at heq
  omega

theorem earlier_tau_collision_card_le (S : Finset ℕ) (N q : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (hq : 1 ≤ q) (hqN : q ≤ N) :
    (S.filter fun p => p < q ∧ LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q).card ≤ Nat.log 2 N := by
  have hsub : (S.filter fun p => p < q ∧ LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q) ⊆
      Ico (q - Nat.log 2 N) q := by
    intro p hp
    obtain ⟨hpS, hpq, heq⟩ := mem_filter.mp hp
    have hp0 : p ≠ 0 := by have hh := hS p hpS; omega
    have hq0 : q ≠ 0 := by omega
    have hd := (tau_collision_distance_le hp0 hq0 heq).trans
      ((vTau_le_natLog hq0).trans (Nat.log_mono_right hqN))
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

def farTauPairs (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p =>
    p.1 < p.2 ∧ LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2 ∧ K < p.2 - p.1

theorem far_tau_pairs_card_eq_sum (S : Finset ℕ) (K : ℕ) :
    (farTauPairs S K).card = ∑ q ∈ S,
      (S.filter fun p => p < q ∧ LambertDigits.Digits.Laws.hTau p = LambertDigits.Digits.Laws.hTau q ∧ K < q - p).card := by
  simp only [farTauPairs, card_filter, sum_product]
  rw [sum_comm]

theorem far_tau_pairs_card_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (farTauPairs S K).card ≤
      (S.filter fun n => K < OmegaIn Set.univ n).card * Nat.log 2 N := by
  rw [far_tau_pairs_card_eq_sum]
  calc
    _ ≤ ∑ q ∈ S, if K < OmegaIn Set.univ q then Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases hbad : K < OmegaIn Set.univ q
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (earlier_tau_collision_card_le S N q (fun n hn => (hS n hn).1)
            (hS q hq).1 (hS q hq).2)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        have hh := (mem_filter.mp hp).2
        have hp0 : p ≠ 0 := by have hs := (hS p (mem_filter.mp hp).1).1; omega
        have hq0 : q ≠ 0 := by have hs := (hS q hq).1; omega
        exact hbad (hh.2.2.trans_le
          ((tau_collision_distance_le hp0 hq0 hh.2.1).trans (vTau_le_OmegaIn q)))
    _ = _ := by simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

def farPairsTau (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (S : Finset ℕ) (K : ℕ) :
    Finset (ℕ × ℕ) :=
  (LambertDigits.Sieve.Shared.tauCollisionPairs R γ S).filter fun p => K < p.2 - p.1

theorem far_pairs_tau_subset (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (S : Finset ℕ) (K : ℕ) :
    farPairsTau R γ S K ⊆ farTauPairs S K := by
  intro p hp
  obtain ⟨hp, hgap⟩ := mem_filter.mp hp
  obtain ⟨hpS, hlt, heq, _, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hpS, hlt, heq, hgap⟩

theorem far_pairs_tau_moment_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (S : Finset ℕ) (N K : ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((farPairsTau R γ S K).card : ℝ) ≤
      (Nat.log 2 N : ℝ) * z ^ (-(K : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((farPairsTau R γ S K).card : ℝ) ≤
      ((S.filter fun n => K < OmegaIn Set.univ n).card : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast (card_le_card (far_pairs_tau_subset R γ S K)).trans
      (far_tau_pairs_card_le S N K hS)
  have ht := mul_le_mul_of_nonneg_right (omega_exception_card_le S N K hS hz1 hz2)
    (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ Nat.log 2 N)
  exact hcard.trans (by convert ht using 1 <;> ring)

def farTau (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (X u : ℝ) : ℝ :=
  ((farPairsTau R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) / u

theorem far_tau_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    farTau R γ X u ≤ farErrorMinus X := by
  have hu0 : 0 < u := by linarith
  let S : Finset ℕ := Ioc ⌊u⌋₊ ⌊2 * u⌋₊
  let N : ℕ := ⌊2 * u⌋₊
  have hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact ⟨by omega, hh.2⟩
  have hN : 1 ≤ N := by
    have hh := Nat.floor_mono (show (1 : ℝ) ≤ 2 * u by linarith)
    simpa only [Nat.floor_one] using hh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (2 * X) :=
    (Real.natLog_le_logb N 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hNpos (by linarith))
  have hlog0 : 0 ≤ Real.logb 2 (2 * X) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hpsum : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤ primeReciprocal (3 * X) := by
    change primeReciprocal (2 * u) ≤ primeReciprocal (3 * X)
    exact prime_reciprocal_mono_far (by linarith)
  have hexp :
      Real.exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
        momentError (3 / 2)) ≤
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz0 : 0 ≤ (3 / 2 : ℝ) ^ (-(H X : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_right hlog hz0) hNle (Nat.cast_nonneg N)
    (mul_nonneg hlog0 hz0)
  have hnum := mul_le_mul hmul hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hlog0 hz0) (by positivity : 0 ≤ 2 * u))
  have hpairs := far_pairs_tau_moment_le R γ S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    farTau R γ X u ≤
        ((Nat.log 2 N : ℝ) * (3 / 2 : ℝ) ^ (-(H X : ℝ)) * (N : ℝ) *
          Real.exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
            momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hpairs hu0.le
    _ ≤ (Real.logb 2 (2 * X) * (3 / 2 : ℝ) ^ (-(H X : ℝ)) * (2 * u) *
          Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hnum hu0.le
    _ = farErrorMinus X := by
      unfold farErrorMinus
      field_simp

theorem far_tau_uniform (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      farTau R γ X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    far_error_minus_tendsto.eventually (ge_mem_nhds hε)] with X hX hbound
  intro u hu huX
  have hsqrt : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  exact (far_tau_le R γ (hsqrt.trans hu) huX).trans hbound

#print axioms far_pairs_tau_moment_le
#print axioms far_tau_uniform

end LambertDigits.Collision
