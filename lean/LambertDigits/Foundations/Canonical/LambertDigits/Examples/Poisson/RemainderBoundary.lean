import LambertDigits.Foundations.Canonical.Foundations_Entropy

/-!
# The actual upper endpoint of the real-scale progression sample

The remainder stays the arithmetic count on the original source.
The bounds hold pointwise and require no statement about its coupling
with the independent Poisson marginal law.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Examples.Poisson

set_option backward.isDefEq.respectTransparency false

/-- The actual omitted prime-divisor count is at most omega. -/
theorem remainder_count_le_omega (D n : ℕ) (inside : Finset ℕ) :
    LambertDigits.Foundations.Entropy.remainderCount D inside n ≤ ArithmeticFunction.cardDistinctFactors n := by
  rw [LambertDigits.Foundations.Entropy.omega_eq_prime_divisor_card]
  exact card_filter_le _ _

/-- A pointwise logarithmic bound, in particular at the additional AP boundary. -/
theorem remainder_count_le_log {n : ℕ} (hn : n ≠ 0) (D : ℕ) (inside : Finset ℕ) :
    (LambertDigits.Foundations.Entropy.remainderCount D inside n : ℝ) ≤ log (n : ℝ) / log 2 := by
  calc
    _ ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ) := by
      exact_mod_cast remainder_count_le_omega D n inside
    _ ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast LambertDigits.Foundations.Entropy.omega_le_log_two hn
    _ ≤ _ := LambertDigits.Foundations.Entropy.nat_log_two_le_real hn

/-- The actual real-scale AP already has at least N/(2Q) points when N >= 4Q. -/
theorem real_remainder_sample_card_lower {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) (s : Fin Q) :
    N / (2 * (Q : ℝ)) ≤ (LambertDigits.Foundations.Entropy.residueClassesSample N Q s).card := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hN0 : 0 ≤ N := by linarith
  have hcount := (abs_lt.mp (LambertDigits.Foundations.Entropy.Remainder.apClass_card_error
    (N := ⌊N⌋₊) (a := s.val) hQ)).1
  have hc : (⌊N⌋₊ : ℝ) / Q < (LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N⌋₊ Q s.val).card + 1 := by
    linarith
  have hcmul := (div_lt_iff₀ hQr).mp hc
  have hfloor := Nat.lt_floor_add_one N
  have hsub : ((LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N⌋₊ Q s.val).card : ℝ) ≤
      (LambertDigits.Foundations.Entropy.residueClassesSample N Q s).card := by
    exact_mod_cast card_le_card (LambertDigits.Foundations.Entropy.Remainder.ap_class_floor_subset hN0 Q s)
  have hmulsub := mul_le_mul_of_nonneg_right hsub hQr.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mpr
  nlinarith

/-- On every point of the actual AP, an offset at most N keeps n+t at most 3N. -/
theorem real_remainder_sample_shifted_bound {N : ℝ} {Q t : ℕ}
    (s : Fin Q) (ht : (t : ℝ) ≤ N) {n : ℕ}
    (hn : n ∈ LambertDigits.Foundations.Entropy.residueClassesSample N Q s) :
    n + t ≠ 0 ∧ ((n+t : ℕ) : ℝ) ≤ 3 * N := by
  obtain ⟨hnI, _⟩ := mem_filter.mp hn
  obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
  have hnpos : 0 < n := by omega
  have hN0 : 0 ≤ N := (Nat.cast_nonneg t).trans ht
  have hnreal : (n : ℝ) ≤ 2 * N :=
    (show (n : ℝ) ≤ ⌊2*N⌋₊ by exact_mod_cast hnhi).trans
      (Nat.floor_le (by linarith))
  refine ⟨by omega, ?_⟩
  push_cast
  linarith

/-- The one-point comparison with the actual omega boundary value inserted.
-/
theorem real_remainder_mean_le_nat_mean {N : ℝ} {Q D t : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N)
    (s : Fin Q) (inside : Finset ℕ) (ht : (t : ℝ) ≤ N) :
    LambertDigits.Foundations.Entropy.Remainder.realAPMean N Q s
        (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (n+t) : ℝ)) ≤
      LambertDigits.Foundations.Entropy.Remainder.apMean ⌊N⌋₊ Q s.val
        (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (n+t) : ℝ)) +
      2 * (Q : ℝ) * log (3*N) / (N * log 2) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNpos : 0 < N := by linarith
  have hC0 : 0 ≤ log (3*N) / log 2 := by
    apply div_nonneg
    · apply log_nonneg
      linarith
    · exact (log_pos one_lt_two).le
  have hbase := LambertDigits.Foundations.Entropy.Remainder.real_ap_mean_le_nat_mean hNpos.le Q s
    (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (n+t) : ℝ)) hC0
    (fun n _ => Nat.cast_nonneg _)
    (fun n hn => (remainder_count_le_log
      (real_remainder_sample_shifted_bound s ht hn).1 D inside).trans
      (div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero
          (real_remainder_sample_shifted_bound s ht hn).1))
          (real_remainder_sample_shifted_bound s ht hn).2)
        (log_pos one_lt_two).le))
  apply hbase.trans
  apply add_le_add le_rfl
  have hlo := real_remainder_sample_card_lower hQ hN s
  calc
    _ ≤ (log (3*N) / log 2) / (N / (2*(Q : ℝ))) :=
      div_le_div_of_nonneg_left hC0 (by positivity) hlo
    _ = _ := by
      field_simp [hNpos.ne', hQr.ne', (log_pos one_lt_two).ne']
      <;> ring

namespace RemainderParameters
open LambertDigits.Foundations.Entropy.ExampleParameters

/-- Every literal offset of Section is eventually at most the source scale N.
-/
theorem offset_field_le_n :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ offsetField Y, (t : ℝ) ≤ N Y := by
  filter_upwards [truncation_length_small] with Y hlen t ht
  have htNat : t ≤ D Y * (ell Y + H0 Y + 1) := by
    have h := mem_range.mp ht
    omega
  have htReal : (t : ℝ) ≤ (D Y : ℝ) * ((ell Y + H0 Y + 1 : ℕ) : ℝ) := by
    exact_mod_cast htNat
  exact htReal.trans (mul_le_mul_of_nonneg_left hlen.le (Nat.cast_nonneg _))

/-- The actual source progression eventually has the size used in the explicit bound. -/
theorem four_framework_modulus_le_n :
    ∀ᶠ Y : ℝ in atTop, 4 * (LambertDigits.Foundations.Entropy.frameworkModulus (D Y) : ℝ) ≤ N Y := by
  filter_upwards [framework_modulus_div_n_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    N_tendsto.eventually_gt_atTop 0] with Y hq hN
  have h := (div_le_iff₀ hN).mp hq
  linarith

/-- The logarithmic value of the additional endpoint is paid uniformly in s and t. -/
theorem real_remainder_mean_le_nat_mean_example :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (D Y)),
      ∀ t ∈ offsetField Y,
      LambertDigits.Foundations.Entropy.Remainder.realAPMean (N Y) (LambertDigits.Foundations.Entropy.frameworkModulus (D Y)) s
          (fun n => (LambertDigits.Foundations.Entropy.remainderCount (D Y) (primeWindowSet Y) (n+t) : ℝ)) ≤
        LambertDigits.Foundations.Entropy.Remainder.apMean ⌊N Y⌋₊ (LambertDigits.Foundations.Entropy.frameworkModulus (D Y)) s.val
          (fun n => (LambertDigits.Foundations.Entropy.remainderCount (D Y) (primeWindowSet Y) (n+t) : ℝ)) +
        2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D Y) : ℝ) * log (3*N Y) / (N Y * log 2) := by
  filter_upwards [offset_field_le_n, four_framework_modulus_le_n] with Y ht hN s t htT
  exact real_remainder_mean_le_nat_mean (LambertDigits.Foundations.Entropy.framework_modulus_pos _) hN s
    (primeWindowSet Y) (ht t htT)

/-- The standard logarithm-versus-positive-power limit with the literal factor 3. -/
theorem log_three_div_root_tendsto :
    Tendsto (fun x : ℝ => log (3*x) / x ^ (1/2 : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ (1/2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)
  have hc : Tendsto (fun x : ℝ => log 3 / x ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, one_div, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hpow).const_mul (log (3 : ℝ))
  have hl : Tendsto (fun x : ℝ => log x / x ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  have h := hc.add hl
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) hx.ne', add_div]

/-- The boundary cost from the additional real-scale endpoint tends to zero. -/
theorem boundary_cost_tendsto :
    Tendsto (fun Y =>
      2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D Y) : ℝ) * log (3*N Y) / (N Y * log 2))
      atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y => (2/log 2) *
      (log (3*N Y) / N Y ^ (1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (log_three_div_root_tendsto.comp N_tendsto).const_mul (2/log 2)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [N_tendsto.eventually_ge_atTop 1] with Y hN
    have hlog : 0 ≤ log (3*N Y) := log_nonneg (by linarith)
    exact div_nonneg (mul_nonneg (by positivity) hlog)
      (mul_nonneg (by linarith) (log_pos one_lt_two).le)
  · filter_upwards [framework_modulus_le_n_rpow (1/2) (by norm_num),
      N_tendsto.eventually_ge_atTop 1] with Y hq hN
    have hN0 : 0 < N Y := by linarith
    have hlog : 0 ≤ log (3*N Y) := log_nonneg (by linarith)
    have hhalf0 : 0 < N Y ^ (1/2 : ℝ) := rpow_pos_of_pos hN0 _
    have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
    have hhalf : N Y ^ (1/2 : ℝ) * N Y ^ (1/2 : ℝ) = N Y := by
      rw [← rpow_add hN0]
      norm_num
    calc
      _ ≤ 2 * N Y ^ (1/2 : ℝ) * log (3*N Y) / (N Y * log 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq (by norm_num)) hlog
      _ = _ := by
        conv_lhs => rhs; lhs; rw [← hhalf]
        field_simp [hhalf0.ne', hlog2.ne']
        <;> ring

end RemainderParameters

set_option pp.proofs false in
#print real_remainder_sample_card_lower
set_option pp.proofs false in
#print remainder_count_le_log
set_option pp.proofs false in
#print real_remainder_mean_le_nat_mean
set_option pp.proofs false in
#print RemainderParameters.boundary_cost_tendsto
#print axioms RemainderParameters.boundary_cost_tendsto
#print axioms remainder_count_le_log
#print axioms real_remainder_sample_card_lower
#print axioms real_remainder_mean_le_nat_mean
#print axioms RemainderParameters.real_remainder_mean_le_nat_mean_example

end LambertDigits.Examples.Poisson
