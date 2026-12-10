import LambertDigits.Probability.ArrayBounds

/-!
# Collision and compensator limits for sequences of finite arrays

Collision lower bounds are expressed by vanishing of the positive
deficit; this needs no upper pair bound. Only the compensator limit
uses the separate one-sided upper pair bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics

namespace LambertDigits.Probability
namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

theorem DV_nonneg (I c : ℕ) (A : ℝ) : 0 ≤ F.DV I c A := by
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) F.Kbar_nonneg)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- An explicit normalized deficit bound from F4, without an upper pair assumption. -/
theorem collision_deficit_le {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    max 0 ((F.Qlambda lam - F.P2) / J) ≤
      F.S2 / J + 2 * (F.DV I c A / J) + 2 * |(F.Flambda lam - F.Qlambda lam) / J| := by
  have hbase := F.collision_lower_value G hJ lam hlam0 hlamL hA
  have hdiv := div_le_div_of_nonneg_right hbase (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
  have hdiff : (F.Qlambda lam - F.P2) / J ≤
      F.S2 / J + 2 * (F.DV I c A / J) - 2 * ((F.Flambda lam - F.Qlambda lam) / J) := by
    ring_nf at hdiv ⊢
    linarith only [hdiv]
  have habs := neg_le_abs ((F.Flambda lam - F.Qlambda lam) / J)
  apply max_le
  · exact add_nonneg
      (add_nonneg (div_nonneg F.S2_nonneg (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (div_nonneg (F.DV_nonneg I c A) (Nat.cast_nonneg _))))
      (mul_nonneg (by norm_num) (abs_nonneg _))
  · linarith

theorem compensator_error_nonneg (lam : S → Fin J → ℝ) :
    0 ≤ F.compensatorError lam := by
  unfold compensatorError
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  apply Finset.sum_nonneg
  intro a _
  exact expectation_nonneg (F.P_nonneg s)
    (fun x => le_min (by norm_num) (abs_nonneg _))

/-- At a constant target, the weighted first moment is the target times the actual total count. -/
theorem flambda_constant (t : ℝ) (hJ : 0 < J) :
    F.Flambda (fun _ _ => t) = t * F.b * J := by
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hJ)
  calc
    F.Flambda (fun _ _ => t) = t * (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a)) := by
      unfold Flambda
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum]
      ring
    _ = t * (F.b * J) := by rw [b, div_mul_cancel₀ _ hJne]
    _ = t * F.b * J := by ring

theorem qlambda_constant (t : ℝ) : F.Qlambda (fun _ _ => t) = t ^ 2 * J := by
  unfold Qlambda
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, F.π_sum, one_mul, mul_comm]

theorem Flambda_b_eq_Qlambda (hJ : 0 < J) :
    F.Flambda (fun _ _ => F.b) = F.Qlambda (fun _ _ => F.b) := by
  rw [F.flambda_constant F.b hJ, F.qlambda_constant F.b]
  ring

end ReadField

section Arrays

variable {S : ℕ → Type*} [∀ n, Fintype (S n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, ReadField (S n) (J n) (k n))
  {m : ∀ n, S n → Fin (k n) → ℕ}
  (G : ∀ n, Geometry (F n) (I n) (c n) (mStar n) (m n))
  (hJ : ∀ n, 0 < J n)

include hJ

/-- For each fixed nonnegative stopping threshold, DV/J vanishes. -/
theorem array_DV_null
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun n => (F n).DV (I n) (c n) A / J n) atTop (𝓝 0) := by
  have hs := array_root_error_zero F hJ hI hK
  have ht := hK.add ((hs.const_mul (Real.sqrt A)).const_mul 2)
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  funext n
  unfold ReadField.DV
  rw [show (c n : ℝ) * A * I n * (F n).Kbar =
    A * ((c n : ℝ) * I n * (F n).Kbar) by ring, Real.sqrt_mul hA]
  ring

include G in
/-- Theorem: variable prescribed targets, without an upper bound on pairs.
-/
theorem array_variable_collision (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (((F n).Qlambda (lam n) - (F n).P2) / J n)) atTop (𝓝 0) := by
  have hL := (F 0).target_bound_nonneg (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hd := array_DV_null F hJ hI hK (L + 2) (by linarith)
  have he := (hS2.add (hd.const_mul 2)).add (hfirst.abs.const_mul 2)
  simp only [abs_zero, mul_zero, add_zero] at he
  apply squeeze_zero (fun n => le_max_left _ _) _ he
  intro n
  exact (F n).collision_deficit_le (G n) (hJ n) (lam n) (hlam0 n) (hlamL n)
    (show L + 1 < L + 2 by linarith)

include G in
/-- The full normalized right side of the stopped inequality vanishes.
The upper pair assumption remains one-sided; its negative part is not assumed. -/
theorem array_rest_null (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (F n).restA (I n) (c n) (L + 2) (F n).S2 (lam n) / J n)
      atTop (𝓝 0) := by
  have hL := (F 0).target_bound_nonneg (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hd := array_DV_null F hJ hI hK (L + 2) (by linarith)
  have he := (hpair.add (hfirst.abs.const_mul 2)).add (hS2.add (hd.const_mul 2))
  simp only [abs_zero, mul_zero, add_zero] at he
  have hnon (n : ℕ) : 0 ≤ (F n).restA (I n) (c n) (L + 2) (F n).S2 (lam n) / J n := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact ((F n).stop_error_nonneg (L + 2) L (lam n)).trans
      ((F n).stopped_cell_inequality (G n) (by linarith) (lam n) (hlam0 n) (hlamL n)
        (by linarith : L + 1 < L + 2))
  apply squeeze_zero hnon _ he
  intro n
  have hp := le_max_right 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n)
  have hf := neg_le_abs (((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
  have heq : (F n).restA (I n) (c n) (L + 2) (F n).S2 (lam n) / J n =
      (((F n).P2 - (F n).Qlambda (lam n)) / J n) -
      2 * (((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n) +
      (F n).S2 / J n + 2 * ((F n).DV (I n) (c n) (L + 2) / J n) := by
    unfold ReadField.restA
    ring
  rw [heq]
  linarith

include G in
/-- Theorem: the averaged capped absolute compensator error tends to zero.
-/
theorem array_compensator_zero (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (F n).compensatorError (lam n)) atTop (𝓝 0) := by
  have hr := array_rest_null F G hJ lam L hlam0 hlamL hI hK hS2 hfirst hpair
  have hs := (Real.continuous_sqrt.tendsto 0).comp hr
  simp only [Real.sqrt_zero] at hs
  have he := hr.add hs
  simp only [add_zero] at he
  apply squeeze_zero (fun n => (F n).compensator_error_nonneg (lam n)) _ he
  intro n
  exact (F n).compensator_finite_one (G n) (hJ n) (lam n) (hlam0 n) (hlamL n) le_rfl

include G in
/-- Theorem at the actual mean intensity b_n. Its required boundedness
follows from I=O(J); no upper pair assumption is introduced.
-/
theorem array_mean_collision
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 ((F n).b ^ 2 - (F n).P2 / J n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCI⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  have hCb : ∀ᶠ n in atTop, (F n).b ≤ C :=
    hCI.mono (fun n hn => ((F n).b_le_incidence (G n)).trans hn)
  let lam : ∀ n, S n → Fin (J n) → ℝ := fun n _ _ => min C (F n).b
  have hlam0 : ∀ n s a, 0 ≤ lam n s a :=
    fun n _ _ => le_min hC.le (F n).b_nonneg
  have hlamC : ∀ n s a, lam n s a ≤ C := fun _ _ _ => min_le_left _ _
  have hlamEq : ∀ᶠ n in atTop, lam n = (fun _ _ => (F n).b) := by
    filter_upwards [hCb] with n hn
    funext s a
    exact min_eq_right hn
  have hfirstEq : (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [hlamEq] with n hn
    rw [hn, (F n).Flambda_b_eq_Qlambda (hJ n), sub_self, zero_div]
  have hfirst : Tendsto
      (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0) := (tendsto_congr' hfirstEq).mpr tendsto_const_nhds
  have ht := array_variable_collision F G hJ lam C hlam0 hlamC hI hK hS2 hfirst
  have heq : (fun n => max 0 (((F n).Qlambda (lam n) - (F n).P2) / J n)) =ᶠ[atTop]
      (fun n => max 0 ((F n).b ^ 2 - (F n).P2 / J n)) := by
    filter_upwards [hlamEq] with n hn
    have hJne : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
    rw [hn, (F n).qlambda_constant, sub_div, mul_div_cancel_right₀ _ hJne]
  exact (tendsto_congr' heq).mp ht

end Arrays

#print axioms array_variable_collision
#print axioms array_mean_collision
#print axioms array_compensator_zero

end LambertDigits.Probability
