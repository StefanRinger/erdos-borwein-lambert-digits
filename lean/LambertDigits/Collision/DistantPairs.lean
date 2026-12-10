import LambertDigits.Collision.FrequencyRates
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer
import LambertDigits.Arithmetic.Model.OutsideSources

/-! # Large source gaps in the minus case

`H X` remains tied to the outer X. The moment input is the established
theorem (3.32), here in its explicit form `moment_prefix_nat_le`.
No additional analytic assumption is introduced.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- Unordered minus collisions with gap greater than K. -/
def farPairsMinus (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (collisionPairsMinus S).filter fun p => K < p.2 - p.1

/-- Natural subtraction in the minus height causes no boundary error:
`2ω(n) ≤ n` ensures the ordinary integer identity. -/
theorem minus_collision_distance_le {p q : ℕ} (heq : hMinus p = hMinus q) :
    q - p ≤ omega q := by
  have hp := two_mul_omega_le p
  have hq := two_mul_omega_le q
  unfold hMinus at heq
  omega

theorem omega_le_OmegaIn_univ (n : ℕ) : omega n ≤ OmegaIn Set.univ n := by
  rw [OmegaIn_univ_eq_cardFactors, LambertDigits.Arithmetic.Model.omega,
    ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

theorem far_pairs_minus_card_eq_sum (S : Finset ℕ) (K : ℕ) :
    (farPairsMinus S K).card =
      ∑ q ∈ S, (S.filter fun p => p < q ∧ hMinus p = hMinus q ∧ K < q - p).card := by
  simp only [farPairsMinus, collisionPairsMinus, filter_filter, card_filter,
    sum_product, and_assoc]
  rw [sum_comm]

/-- Every late partner belongs to the exceptional omega set; the number
of its early partners is bounded by log₂N (paper 2408–2411). -/
theorem far_pairs_minus_card_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (farPairsMinus S K).card ≤
      ((S.filter fun n => K < OmegaIn Set.univ n).card) * Nat.log 2 N := by
  rw [far_pairs_minus_card_eq_sum]
  calc
    _ ≤ ∑ q ∈ S, if K < OmegaIn Set.univ q then Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases hbad : K < OmegaIn Set.univ q
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (earlier_collision_card_le_minus S N q (hS q hq).1 (hS q hq).2)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        have hh := (mem_filter.mp hp).2
        exact hbad (hh.2.2.trans_le
          ((minus_collision_distance_le hh.2.1).trans (omega_le_OmegaIn_univ q)))
    _ = _ := by
      simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- Markov from the established moment (3.32), without a squarefreeness assumption. -/
theorem omega_exception_card_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (((S.filter fun n => K < OmegaIn Set.univ n).card : ℕ) : ℝ) ≤
      z ^ (-(K : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hh := weighted_shifted_Omega_tail_le Set.univ S ({0} : Finset ℕ)
    (fun _ => (1 : ℝ)) N (β := 1) (z := z) (B := (K : ℝ)) (by norm_num)
    (by intro n hn; constructor <;> norm_num)
    (by
      intro n hn t ht
      have ht0 : t = 0 := by simpa only [mem_singleton] using ht
      subst t
      simpa using hS n hn) hz1 hz2
  simpa using hh

/-- A finite distant pair bound with the exact moment factor. -/
theorem far_pairs_minus_moment_le (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((farPairsMinus S K).card : ℝ) ≤
      (Nat.log 2 N : ℝ) * z ^ (-(K : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((farPairsMinus S K).card : ℝ) ≤
      ((S.filter fun n => K < OmegaIn Set.univ n).card : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast far_pairs_minus_card_le S N K hS
  have htail := mul_le_mul_of_nonneg_right (omega_exception_card_le S N K hS hz1 hz2)
    (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ Nat.log 2 N)
  exact hcard.trans (by convert htail using 1 <;> ring)

/-- The normalized contribution of the omitted large gaps. -/
def farMinus (X u : ℝ) : ℝ :=
  ((farPairsMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (H X)).card : ℝ) / u

/-- A majorant independent of the inner scale u. -/
def farErrorMinus (X : ℝ) : ℝ :=
  2 * Real.logb 2 (2 * X) * (3 / 2 : ℝ) ^ (-(H X : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))

/-- Monotonicity of the prime reciprocal sum appearing in the moment. -/
theorem prime_reciprocal_mono_far : Monotone primeReciprocal := by
  intro x y hxy
  unfold primeReciprocal PrimeGapNormality.Prime.mertensPrimeReciprocalSum
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy))
    (fun p _ _ => by positivity)

/-- The majorant holds throughout the inner scale band, in fact for every
1 ≤ u ≤ X. In particular, no inner H(u) is substituted. -/
theorem far_minus_le {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    farMinus X u ≤ farErrorMinus X := by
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
  have hpairs := far_pairs_minus_moment_le S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    farMinus X u ≤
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

/-- Nonnegativity at the inner source scale. -/
theorem far_minus_nonneg (X : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ farMinus X u := by
  unfold farMinus
  positivity

/-- The explicit majorant is nonnegative on the relevant half-line. -/
theorem far_error_minus_nonneg {X : ℝ} (hX : 1 ≤ X) : 0 ≤ farErrorMinus X := by
  have hh : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  unfold farErrorMinus
  positivity

/-- The Mertens O(1) term and the factor log u are absorbed by the quadratic
H(X). No quantitative correlation assumption is required. -/
theorem far_error_minus_tendsto : Tendsto farErrorMinus atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := LambertDigits.Arithmetic.Model.PaperArray.primeReciprocal_threeY_upper
  let A : ℝ := C / 2 + momentError (3 / 2)
  let B : ℝ := (4 / Real.log 2) * Real.exp A
  have hlim : Tendsto (fun X => B * Real.exp (-lambda X)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp lambda_tendsto).const_mul B
  apply squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
        exact far_error_minus_nonneg hX) ?_ hlim
  filter_upwards [hC, eventually_ge_atTop (2 : ℝ),
    lambda_tendsto.eventually_ge_atTop 8] with X hCX hX hlam
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogup : Real.logb 2 (2 * X) ≤ (2 / Real.log 2) * Real.exp (lambda X) := by
    have hh : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    calc
      Real.logb 2 (2 * X) = (Real.log 2 + Real.log X) / Real.log 2 := by
        rw [Real.logb, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
      _ ≤ (2 * Real.log X) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hlog2.le
      _ = (2 / Real.log 2) * Real.exp (lambda X) := by
        rw [lambda, Real.exp_log hlogX]
        ring
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hlogz : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at hh
    exact hh
  have hmul := mul_le_mul_of_nonneg_right hlogz (Nat.cast_nonneg (H X) : (0 : ℝ) ≤ H X)
  have hquad : 0 ≤ lambda X * (lambda X - 8) :=
    mul_nonneg (by linarith) (by linarith)
  have hC' : primeReciprocal (3 * X) ≤ lambda X + C := hCX
  have hexp : lambda X + Real.log (3 / 2) * (-(H X : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2) ≤ A - lambda X := by
    dsimp [A]
    nlinarith
  calc
    farErrorMinus X ≤
        2 * ((2 / Real.log 2) * Real.exp (lambda X)) *
          (3 / 2 : ℝ) ^ (-(H X : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
      unfold farErrorMinus
      gcongr
    _ = (4 / Real.log 2) * Real.exp (lambda X +
        Real.log (3 / 2) * (-(H X : ℝ)) + (1 / 2 : ℝ) * primeReciprocal (3 * X) +
          momentError (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [show lambda X + Real.log (3 / 2) * (-(H X : ℝ)) +
          (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2) =
          lambda X + (Real.log (3 / 2) * (-(H X : ℝ)) +
            ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) by ring,
        Real.exp_add, Real.exp_add]
      simp_rw [Real.exp_add]
      ring
    _ ≤ (4 / Real.log 2) * Real.exp (A - lambda X) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = B * Real.exp (-lambda X) := by
      dsimp [B]
      rw [sub_eq_add_neg, Real.exp_add]
      ring

/-- The uniform vanishing required in the paper over every inner scale
√X ≤ u ≤ X; X and hence H are quantified before u. -/
theorem far_minus_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      farMinus X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    far_error_minus_tendsto.eventually (ge_mem_nhds hε)] with X hX hbound
  intro u hu huX
  have hsqrt : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  exact (far_minus_le (hsqrt.trans hu) huX).trans hbound

#print axioms minus_collision_distance_le
#print axioms far_pairs_minus_card_le
#print axioms omega_exception_card_le
#print axioms far_pairs_minus_moment_le
#print axioms far_minus_le
#print axioms far_error_minus_tendsto
#print axioms far_minus_uniform

end LambertDigits.Collision
