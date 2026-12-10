import LambertDigits.Collision.DistantPairs
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-!
# Large source gaps for n + ω(n)

A large gap now forces a large exponent
at the earlier source. The established moment and the same outer
majorant as in the minus case remain applicable.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def farPairsPlus (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (collisionPairs S).filter fun p => K < p.2 - p.1

/-- The plus sign moves the large Ω exception to the earlier source. -/
theorem plus_collision_distance_le {p q : ℕ} (heq : hPlus p = hPlus q) :
    q - p ≤ omega p := by
  unfold hPlus at heq
  omega

theorem later_collision_card_le_plus (S : Finset ℕ) (N p : ℕ)
    (hp : 1 ≤ p) (hpN : p ≤ N) :
    (S.filter fun q => p < q ∧ hPlus p = hPlus q).card ≤ Nat.log 2 N := by
  have hsub : (S.filter fun q => p < q ∧ hPlus p = hPlus q) ⊆
      Ioc p (p + Nat.log 2 N) := by
    intro q hq
    obtain ⟨hqS, hpq, heq⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨hpq, earlier_collision_displacement hp hpN heq⟩
  exact (card_le_card hsub).trans (by simp)

theorem far_pairs_plus_card_eq_sum (S : Finset ℕ) (K : ℕ) :
    (farPairsPlus S K).card =
      ∑ p ∈ S, (S.filter fun q => p < q ∧ hPlus p = hPlus q ∧ K < q - p).card := by
  simp only [farPairsPlus, collisionPairs, filter_filter, card_filter,
    sum_product, and_assoc]

theorem far_pairs_plus_card_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (farPairsPlus S K).card ≤
      ((S.filter fun n => K < OmegaIn Set.univ n).card) * Nat.log 2 N := by
  rw [far_pairs_plus_card_eq_sum]
  calc
    _ ≤ ∑ p ∈ S, if K < OmegaIn Set.univ p then Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hbad : K < OmegaIn Set.univ p
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (later_collision_card_le_plus S N p (hS p hp).1 (hS p hp).2)
        intro q hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1,
          (mem_filter.mp hq).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro q hq
        have hh := (mem_filter.mp hq).2
        exact hbad (hh.2.2.trans_le
          ((plus_collision_distance_le hh.2.1).trans (omega_le_OmegaIn_univ p)))
    _ = _ := by
      simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- The actual established Ω moment, summed at the earlier partner. -/
theorem far_pairs_plus_moment_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((farPairsPlus S K).card : ℝ) ≤
      (Nat.log 2 N : ℝ) * z ^ (-(K : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((farPairsPlus S K).card : ℝ) ≤
      ((S.filter fun n => K < OmegaIn Set.univ n).card : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast far_pairs_plus_card_le S N K hS
  have htail := mul_le_mul_of_nonneg_right (omega_exception_card_le S N K hS hz1 hz2)
    (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ Nat.log 2 N)
  exact hcard.trans (by convert htail using 1 <;> ring)

def farPlus (X u : ℝ) : ℝ :=
  ((farPairsPlus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) / u

/-- H(X) and the entire majorant remain fixed at the outer parameter. -/
theorem far_plus_le {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    farPlus X u ≤ farErrorMinus X := by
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
  have hpairs := far_pairs_plus_moment_le S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    farPlus X u ≤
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

theorem far_plus_nonneg (X : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ farPlus X u := by
  unfold farPlus
  positivity

/-- The established common majorant gives the uniform rate. -/
theorem far_plus_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      farPlus X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    far_error_minus_tendsto.eventually (ge_mem_nhds hε)] with X hX hbound
  intro u hu huX
  have hsqrt : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  exact (far_plus_le (hsqrt.trans hu) huX).trans hbound

#print axioms plus_collision_distance_le
#print axioms far_pairs_plus_card_le
#print axioms far_pairs_plus_moment_le
#print axioms far_plus_le
#print axioms far_plus_uniform

end LambertDigits.Collision
