import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderBoundary
import LambertDigits.Arithmetic.Model.ParameterRatios

/-!
# The complete remainder costs for the literal example parameters

The larger divisibility mask serves only as an established upper budget.
The actual single reading record is a deterministic projection of it.
No independence of the remainder from the coupled model is assumed.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Examples.Poisson

set_option backward.isDefEq.respectTransparency false
open LambertDigits.Foundations.Entropy

/-- No prime larger than D divides the literal modulus L*. -/
theorem framework_modulus_coprime_prime {D p : ℕ} (hp : p.Prime) (hpD : D < p) :
    Nat.Coprime (frameworkModulus D) p := by
  apply Nat.Coprime.symm
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have hmem := hp.mem_primeFactors hdiv (Nat.lcmUpto_ne_zero D)
    change p ∈ (Nat.lcmUpto D).primeFactors at hmem
    rw [Nat.primeFactors_lcmUpto] at hmem
    exact (not_le_of_gt hpD) (Nat.le_of_mem_primesLE hmem)
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqR,hqP⟩ := mem_filter.mp hq
    apply (Nat.coprime_primes hp hqP).mpr
    have hqD : q ≤ D := by have := mem_range.mp hqR; omega
    omega

/-- The natural floor-scale AP itself has the lower bound needed for its error term. -/
theorem natRestProbe_card_lower {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) (s : Fin Q) :
    N / (2 * (Q : ℝ)) ≤ (LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N⌋₊ Q s.val).card := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hcount := (abs_lt.mp (LambertDigits.Foundations.Entropy.Remainder.apClass_card_error
    (N := ⌊N⌋₊) (a := s.val) hQ)).1
  have hc : (⌊N⌋₊ : ℝ) / Q < (LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N⌋₊ Q s.val).card + 1 := by
    linarith
  have hcmul := (div_lt_iff₀ hQr).mp hc
  have hfloor := Nat.lt_floor_add_one N
  apply (div_le_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mpr
  nlinarith

namespace RemainderParameters
open LambertDigits.Foundations.Entropy.ExampleParameters

/-- A convenient natural square above every n+t; its square root is exact. -/
def remainderUpperBound (Y : ℝ) : ℕ := (2 * ⌈sqrt (N Y)⌉₊)^2

@[simp] theorem sqrt_remainder_upper_bound (Y : ℝ) :
    Nat.sqrt (remainderUpperBound Y) = 2 * ⌈sqrt (N Y)⌉₊ := by
  simp only [remainderUpperBound, Nat.sqrt_eq']

/-- The rounding in this auxiliary upper bound changes only absolute constants. -/
theorem remainder_upper_bound_bounds {Y : ℝ} (hN : 16 ≤ N Y) :
    3 * N Y ≤ (remainderUpperBound Y : ℝ) ∧
    sqrt (N Y) ≤ (Nat.sqrt (remainderUpperBound Y) : ℝ) ∧
    (Nat.sqrt (remainderUpperBound Y) : ℝ) ≤ 4 * sqrt (N Y) ∧
    (Nat.sqrt (remainderUpperBound Y) : ℝ) ≤ N Y := by
  have hN0 : 0 ≤ N Y := by linarith
  have hs0 := sqrt_nonneg (N Y)
  have hsq := sq_sqrt hN0
  have hs4 : 4 ≤ sqrt (N Y) := by nlinarith
  have hceil : sqrt (N Y) ≤ (⌈sqrt (N Y)⌉₊ : ℝ) := Nat.le_ceil _
  have hceilup : (⌈sqrt (N Y)⌉₊ : ℝ) < sqrt (N Y) + 1 :=
    Nat.ceil_lt_add_one hs0
  have hceilsq := pow_le_pow_left₀ hs0 hceil 2
  have hprod : 0 ≤ sqrt (N Y) * (sqrt (N Y) - 4) :=
    mul_nonneg hs0 (by linarith)
  rw [sqrt_remainder_upper_bound]
  push_cast
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · unfold remainderUpperBound
    push_cast
    nlinarith
  · nlinarith

/-- Q/sqrt(N) tends to zero; the already proved Q <= N^a is used at a=1/4. -/
theorem framework_modulus_div_root_tendsto :
    Tendsto (fun Y => (frameworkModulus (D Y) : ℝ) / sqrt (N Y)) atTop (𝓝 0) := by
  have hquarter : Tendsto (fun Y => N Y ^ (1/4 : ℝ)) atTop atTop :=
    by simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp N_tendsto
  have hmajor : Tendsto (fun Y => 1 / N Y ^ (1/4 : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hquarter
  apply squeeze_zero' ?_ ?_ hmajor
  · exact Eventually.of_forall fun Y => div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)
  · filter_upwards [framework_modulus_le_n_rpow (1/4) (by norm_num),
      N_tendsto.eventually_gt_atTop 0] with Y hq hN
    have ha : 0 < N Y ^ (1/4 : ℝ) := rpow_pos_of_pos hN _
    have hs : 0 < sqrt (N Y) := sqrt_pos.mpr hN
    have hid : N Y ^ (1/4 : ℝ) * N Y ^ (1/4 : ℝ) = sqrt (N Y) := by
      rw [← rpow_add hN, sqrt_eq_rpow]
      norm_num
    calc
      _ ≤ N Y ^ (1/4 : ℝ) / sqrt (N Y) :=
        div_le_div_of_nonneg_right hq hs.le
      _ = _ := by
        rw [← hid]
        field_simp [ha.ne']
        <;> ring

/-- The finite natural-AP counting error is uniformly at most one eventually. -/
theorem nat_remainder_boundary_le_one :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (D Y)),
      2 * (Nat.sqrt (remainderUpperBound Y) : ℝ) /
        (LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N Y⌋₊ (frameworkModulus (D Y)) s.val).card ≤ 1 := by
  have hr := framework_modulus_div_root_tendsto.const_mul 16
  simp only [mul_zero] at hr
  filter_upwards [four_framework_modulus_le_n, N_tendsto.eventually_ge_atTop 16,
    hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hsize hN hrate s
  have hN0 : 0 < N Y := by linarith
  have hQ0 : (0 : ℝ) < frameworkModulus (D Y) := by exact_mod_cast framework_modulus_pos _
  have hs0 : 0 < sqrt (N Y) := sqrt_pos.mpr hN0
  have hc := natRestProbe_card_lower (framework_modulus_pos (D Y)) hsize s
  have hroot := (remainder_upper_bound_bounds hN).2.2.1
  have hsquare := sq_sqrt hN0.le
  calc
    _ ≤ 2 * (4 * sqrt (N Y)) /
        (N Y / (2 * (frameworkModulus (D Y) : ℝ))) := by
      apply div_le_div₀
      · positivity
      · exact mul_le_mul_of_nonneg_left hroot (by norm_num)
      · positivity
      · exact hc
    _ = 16 * ((frameworkModulus (D Y) : ℝ) / sqrt (N Y)) := by
      conv_lhs => rhs; lhs; rw [← hsquare]
      field_simp [hQ0.ne', hs0.ne']
      <;> ring
    _ ≤ 1 := hrate

/-- The literal power cutoff tends to infinity through all real output scales. -/
theorem prime_window_upper_tendsto :
    Tendsto (fun Y => N Y ^ (1 / lambda Y ^ 4)) atTop atTop := by
  apply LambertDigits.Arithmetic.Model.PaperParameter.window_upper_tendsto.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  simpa only [LambertDigits.Arithmetic.Model.PaperParameter.meanUpperBound, one_div] using
    LambertDigits.Arithmetic.Model.PaperParameter.window_upper_eq_mean_upper_bound hY

/-- The full finite Mertens-window conditions are consequences of the exact parameters. -/
theorem remainder_window_conditions :
    ∀ᶠ Y : ℝ in atTop,
      1 < N Y ∧ 0 < lambda Y ^ 4 ∧ 2 ≤ lambda Y ^ 12 ∧
      2 ≤ N Y ^ (1/lambda Y^4) ∧
      N Y ^ (1/lambda Y^4) ≤ (Nat.sqrt (remainderUpperBound Y) : ℝ) ∧
      (Nat.sqrt (remainderUpperBound Y) : ℝ) ≤ N Y := by
  filter_upwards [N_tendsto.eventually_ge_atTop 16,
    lambda_tendsto.eventually_ge_atTop 2,
    prime_window_upper_tendsto.eventually_ge_atTop 2] with Y hN hl hcut
  have hl0 : 0 < lambda Y := by linarith
  have hp4 : (2 : ℝ)^4 ≤ lambda Y^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have hp12 : (2 : ℝ)^12 ≤ lambda Y^12 := pow_le_pow_left₀ (by norm_num) hl 12
  have he : 1/lambda Y^4 ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hl0 4)).mpr
    norm_num at hp4
    linarith
  refine ⟨by linarith, pow_pos hl0 4, by norm_num at hp12 ⊢; linarith,
    hcut, ?_, (remainder_upper_bound_bounds hN).2.2.2⟩
  calc
    _ ≤ N Y ^ (1/2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) he
    _ = sqrt (N Y) := (sqrt_eq_rpow _).symm
    _ ≤ _ := (remainder_upper_bound_bounds hN).2.1

/-- The natural dyadic source has the exact floor size required by the theorem.
-/
theorem nat_remainder_sample_large :
    ∀ᶠ Y : ℝ in atTop, 2 * frameworkModulus (D Y) ≤ ⌊N Y⌋₊ := by
  filter_upwards [four_framework_modulus_le_n] with Y hN
  apply Nat.le_floor
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (D Y))]

/-- Every genuine shifted source point lies below the auxiliary natural square. -/
theorem nat_remainder_shifted_le_upper_bound :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (D Y)), ∀ t ∈ offsetField Y,
      ∀ n ∈ LambertDigits.Foundations.Entropy.Remainder.apClass ⌊N Y⌋₊ (frameworkModulus (D Y)) s.val,
      n+t ≤ remainderUpperBound Y := by
  filter_upwards [offset_field_le_n, N_tendsto.eventually_ge_atTop 16]
    with Y ht hN s t htT n hn
  have hreal := (real_remainder_sample_shifted_bound s (ht t htT)
    (LambertDigits.Foundations.Entropy.Remainder.ap_class_floor_subset (by linarith : 0 ≤ N Y) _ s hn)).2
  exact_mod_cast hreal.trans (remainder_upper_bound_bounds hN).1

/-- Literal prime-window membership, including its strict real lower boundary. -/
theorem prime_window_contains {Y : ℝ} {p : ℕ} (hp : p.Prime)
    (hlo : lambda Y ^ 12 < (p : ℝ)) (hhi : (p : ℝ) ≤ N Y ^ (1/lambda Y^4)) :
    p ∈ primeWindowSet Y := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr ?_,hp,hlo⟩
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  simpa only [one_div] using hhi

/-- A fixed absolute first-moment coefficient, entirely supplied by Mertens II. -/
def remainderMomentConstant : ℝ := 20 + 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant

theorem remainder_moment_constant_pos : 0 < remainderMomentConstant := by
  unfold remainderMomentConstant
  linarith [LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_ge_one]

/-- The actual finite natural-AP remainder moment is O(nu), uniformly in residue and offset. -/
theorem nat_remainder_mean_le_nu :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (D Y)), ∀ t ∈ offsetField Y,
      LambertDigits.Foundations.Entropy.Remainder.apMean ⌊N Y⌋₊ (frameworkModulus (D Y)) s.val
        (fun n => (remainderCount (D Y) (primeWindowSet Y) (n+t) : ℝ)) ≤
      (remainderMomentConstant - 1) * nu Y := by
  filter_upwards [nat_remainder_sample_large, remainder_window_conditions,
    nat_remainder_shifted_le_upper_bound, nat_remainder_boundary_le_one,
    lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 1]
    with Y hsize hwin hX herr hl hnu s t ht
  have hm := LambertDigits.Foundations.Entropy.Remainder.remainder_mean_logarithmic
    (framework_modulus_pos (D Y)) hsize s.val t (remainderUpperBound Y) (primeWindowSet Y)
    (fun p hp hpD _ _ => framework_modulus_coprime_prime hp hpD) (hX s t ht)
    hwin.1 hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hwin.2.2.2.2.1 hwin.2.2.2.2.2
    (fun p hp _ hlo hhi => prime_window_contains hp hlo hhi)
  have hlo : log (log (lambda Y ^ 12)) ≤ 12 * nu Y := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    change log (12 * nu Y) ≤ 12 * nu Y
    exact log_le_self (by linarith)
  have hlogu : log (lambda Y ^ 4) = 4 * nu Y := by
    rw [log_pow]
    rfl
  rw [hlogu] at hm
  have hC := LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_ge_one
  have hmul : 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant ≤
      (3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant) * nu Y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnu
      (show 0 ≤ 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant by linarith)
  unfold remainderMomentConstant
  linarith [herr s]

/-- The real-scale remainder moment includes, and pays for, the extra upper endpoint. -/
theorem real_remainder_mean_le_nu :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (D Y)), ∀ t ∈ offsetField Y,
      LambertDigits.Foundations.Entropy.Remainder.realAPMean (N Y) (frameworkModulus (D Y)) s
        (fun n => (remainderCount (D Y) (primeWindowSet Y) (n+t) : ℝ)) ≤
      remainderMomentConstant * nu Y := by
  filter_upwards [nat_remainder_mean_le_nu, real_remainder_mean_le_nat_mean_example,
    boundary_cost_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    nu_tendsto.eventually_ge_atTop 1] with Y hnat hreal hrand hnu s t ht
  have ha := hnat s t ht
  have hb := hreal s t ht
  nlinarith

/-- The true finite real AP, before the later coupling, as a weighted sample. -/
theorem real_sample_mean {N : ℝ} {Q : ℕ} (s : Fin Q)
    (hS : (residueClassesSample N Q s).Nonempty) (f : ℕ → ℝ) :
    (LambertDigits.Averages.Sample.uniformOn (residueClassesSample N Q s) hS).mean f =
      LambertDigits.Foundations.Entropy.Remainder.realAPMean N Q s f := by
  unfold LambertDigits.Averages.Sample.mean LambertDigits.Averages.Sample.uniformOn
    LambertDigits.Foundations.Entropy.Remainder.realAPMean
  rw [← mul_sum]
  ring

/-- The mean entropy of the literal omitted-count vector on the divisor mask. -/
def remainderEntropyCost (Y : ℝ) : ℝ :=
  (∑ s : Fin (frameworkModulus (D Y)),
    discreteEntropyBit
      (uniformMass (residueClassesSample (N Y) (frameworkModulus (D Y)) s))
      (LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s.val)) /
    (frameworkModulus (D Y) : ℝ)

/-- E1 and the existing exact mask average, now on the actual real-scale source. -/
theorem remainder_entropy_cost_le :
    ∀ᶠ Y : ℝ in atTop,
      remainderEntropyCost Y ≤ (offsetField Y).card * LambertDigits.Arithmetic.Model.divisorDensity (D Y) *
        (logb 2 (1 + remainderMomentConstant * nu Y) + 3) := by
  filter_upwards [real_remainder_mean_le_nu, four_framework_modulus_le_n]
    with Y hm hsize
  have hsize2 : 2 * (frameworkModulus (D Y) : ℝ) ≤ N Y := by
    linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (D Y))]
  have hS (s : Fin (frameworkModulus (D Y))) :
      (residueClassesSample (N Y) (frameworkModulus (D Y)) s).Nonempty :=
    LambertDigits.Foundations.Entropy.residue_classes_sample_nonempty (framework_modulus_pos _) hsize2 s
  let S (s : Fin (frameworkModulus (D Y))) : LambertDigits.Averages.Sample ℕ :=
    LambertDigits.Averages.Sample.uniformOn
      (residueClassesSample (N Y) (frameworkModulus (D Y)) s) (hS s)
  have he (s : Fin (frameworkModulus (D Y))) :
      discreteEntropyBit
        (uniformMass (residueClassesSample (N Y) (frameworkModulus (D Y)) s))
        (LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s.val) =
      (S s).H (LambertDigits.Foundations.Entropy.Remainder.remainderVector (D Y) (primeWindowSet Y) (offsetField Y) s.val) := by
    rw [uniform_mass_eq_sample _ (hS s), discrete_entropy_bit_sample]
  have hbudget := averaged_remainder_record (D Y) (offsetField Y) S
    (fun _s t n => (remainderCount (D Y) (primeWindowSet Y) (n+t) : ℤ))
    (m := remainderMomentConstant * nu Y) (by
      intro s t ht
      have heval (n : ℕ) :
          |((remainderCount (D Y) (primeWindowSet Y) (n+t) : ℤ) : ℝ)| =
          (remainderCount (D Y) (primeWindowSet Y) (n+t) : ℝ) := by
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)
      simpa only [S, heval, real_sample_mean] using hm s t (mem_filter.mp ht).1)
  unfold remainderEntropyCost
  simp_rw [he]
  simpa only [LambertDigits.Foundations.Entropy.Remainder.remainderVector] using hbudget

/-- Nonnegativity is used only on the eventually nonempty genuine source. -/
theorem remainder_entropy_cost_nonneg :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ remainderEntropyCost Y := by
  filter_upwards [four_framework_modulus_le_n] with Y hsize
  have hsize2 : 2 * (frameworkModulus (D Y) : ℝ) ≤ N Y := by
    linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (D Y))]
  unfold remainderEntropyCost
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro s _
  have hS := LambertDigits.Foundations.Entropy.residue_classes_sample_nonempty (framework_modulus_pos _) hsize2 s
  rw [uniform_mass_eq_sample _ hS, discrete_entropy_bit_sample]
  exact LambertDigits.Averages.Sample.H_nonneg _ _

/-- The actual offset count has a bounded ratio to M*ell, including both endpoints. -/
theorem offset_field_card_le_eight :
    ∀ᶠ Y : ℝ in atTop,
      ((offsetField Y).card : ℝ) ≤
        8 * (((dilations (D Y)).card : ℝ) * ell Y) := by
  filter_upwards [H0_div_ell_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ell_tendsto.eventually_ge_atTop 1] with Y hratio hell
  have hell0 : (0 : ℝ) < ell Y := by exact_mod_cast hell
  have hHreal : (H0 Y : ℝ) ≤ ell Y := (div_le_one hell0).mp hratio
  have hH : H0 Y ≤ ell Y := by exact_mod_cast hHreal
  have hD : 0 < D Y := LambertDigits.Arithmetic.Model.PaperParameter.D_pos Y
  have hmul : 1 ≤ D Y * ell Y := Nat.mul_pos hD hell
  have hlen : ell Y + H0 Y + 1 ≤ 3 * ell Y := by omega
  have hT : (offsetField Y).card ≤ 4 * D Y * ell Y := by
    rw [offset_field_card]
    nlinarith [Nat.mul_le_mul_left (D Y) hlen]
  have hD2 : D Y ≤ 2 * (dilations (D Y)).card := by
    rw [dilations_card]
    omega
  have hfinal : (offsetField Y).card ≤ 8 * ((dilations (D Y)).card * ell Y) := by
    nlinarith [Nat.mul_le_mul_right (ell Y) hD2]
  exact_mod_cast hfinal

/-- A fixed coefficient for the logarithmic one-coordinate entropy bound. -/
def remainderEntropyConstant : ℝ :=
  logb 2 (1 + remainderMomentConstant) + 5 + 2 / log 2

theorem remainder_entropy_constant_pos : 0 < remainderEntropyConstant := by
  have hlog : 0 ≤ logb 2 (1 + remainderMomentConstant) :=
    logb_nonneg one_lt_two (by linarith [remainder_moment_constant_pos])
  have htwo : 0 < 2 / log (2 : ℝ) := div_pos (by norm_num) (log_pos one_lt_two)
  unfold remainderEntropyConstant
  linarith

/-- The exact rounded D relates log(nu) to log(log D), sufficient for the density rate.
-/
theorem single_remainder_budget_le_loglog_d :
    ∀ᶠ Y : ℝ in atTop,
      logb 2 (1 + remainderMomentConstant * nu Y) + 3 ≤
        remainderEntropyConstant * (1 + log (log (D Y))) := by
  filter_upwards [nu_tendsto.eventually_ge_atTop 16] with Y hnu
  have hnu0 : 0 < nu Y := by linarith
  have hs4 : 4 ≤ sqrt (nu Y) := by
    nlinarith [sqrt_nonneg (nu Y), sq_sqrt hnu0.le]
  have hDlow := LambertDigits.Arithmetic.Model.PaperParameter.log_D_lower Y hnu
  have hlogD : 2 ≤ log (D Y : ℝ) := by linarith
  have hx : 0 ≤ log (log (D Y : ℝ)) := log_nonneg (by linarith)
  have hlognu : log (nu Y) ≤ 2 * log (log (D Y : ℝ)) + 2 * log 2 := by
    have h := log_le_log (by positivity : 0 < sqrt (nu Y) / 2) hDlow
    rw [log_div (sqrt_pos.mpr hnu0).ne' (by norm_num : (2 : ℝ) ≠ 0),
      log_sqrt hnu0.le] at h
    linarith
  have hK := remainder_moment_constant_pos
  have hK1 : 0 < 1 + remainderMomentConstant := by linarith
  have harg : 0 < 1 + remainderMomentConstant * nu Y := by positivity
  have hargup : 1 + remainderMomentConstant * nu Y ≤
      (1 + remainderMomentConstant) * nu Y := by nlinarith
  have hlogarg : log (1 + remainderMomentConstant * nu Y) ≤
      log (1 + remainderMomentConstant) +
        2 * log (log (D Y : ℝ)) + 2 * log 2 := by
    have h := log_le_log harg hargup
    rw [log_mul hK1.ne' hnu0.ne'] at h
    linarith
  have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hA : 0 ≤ logb 2 (1 + remainderMomentConstant) + 5 := by
    have := logb_nonneg one_lt_two (by linarith : 1 ≤ 1 + remainderMomentConstant)
    linarith
  have hB : 0 ≤ 2 / log (2 : ℝ) := by positivity
  calc
    _ ≤ logb 2 (1 + remainderMomentConstant) + 5 +
        (2 / log 2) * log (log (D Y : ℝ)) := by
      have h := div_le_div_of_nonneg_right hlogarg hlog2.le
      calc
        _ ≤ (log (1 + remainderMomentConstant) +
            2 * log (log (D Y : ℝ)) + 2 * log 2) / log 2 + 3 :=
          add_le_add h le_rfl
        _ = _ := by unfold logb; field_simp [hlog2.ne']; ring
    _ ≤ _ := by
      unfold remainderEntropyConstant
      nlinarith [mul_nonneg hA hx]

/-- The full scalar entropy budget vanishes, with the literal nu and rounded D. -/
theorem remainder_entropy_factor_tendsto :
    Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (D Y) *
      (logb 2 (1 + remainderMomentConstant * nu Y) + 3)) atTop (𝓝 0) := by
  have hmajor := (LambertDigits.Foundations.Entropy.divisor_density_remainder_budget_tendsto.comp D_tendsto).const_mul
    remainderEntropyConstant
  simp only [mul_zero, Function.comp_def] at hmajor
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hnu
    have h := logb_nonneg one_lt_two
      (show 1 ≤ 1 + remainderMomentConstant * nu Y by
        linarith [mul_nonneg remainder_moment_constant_pos.le hnu])
    exact mul_nonneg (LambertDigits.Foundations.Entropy.divisor_density_nonneg _) (by linarith)
  · filter_upwards [single_remainder_budget_le_loglog_d] with Y hY
    have h := mul_le_mul_of_nonneg_left hY (LambertDigits.Foundations.Entropy.divisor_density_nonneg (D Y))
    simpa only [mul_left_comm] using h

/-- Complete Section-4 rest entropy rate on the actual real APs. -/
theorem remainder_entropy_cost_tendsto :
    Tendsto (fun Y => remainderEntropyCost Y /
      (((dilations (D Y)).card : ℝ) * ell Y)) atTop (𝓝 0) := by
  have hmajor := remainder_entropy_factor_tendsto.const_mul 8
  simp only [mul_zero] at hmajor
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [remainder_entropy_cost_nonneg] with Y hY
    exact div_nonneg hY (by positivity)
  · filter_upwards [remainder_entropy_cost_le, offset_field_card_le_eight,
      ell_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 0]
      with Y hcost hcard hell hnu
    have hM : 0 < (dilations (D Y)).card :=
      dilations_card_pos (LambertDigits.Arithmetic.Model.PaperParameter.D_pos Y)
    have hden : 0 < (((dilations (D Y)).card : ℝ) * ell Y) := by positivity
    have hbudget : 0 ≤ LambertDigits.Arithmetic.Model.divisorDensity (D Y) *
        (logb 2 (1 + remainderMomentConstant * nu Y) + 3) := by
      apply mul_nonneg (LambertDigits.Foundations.Entropy.divisor_density_nonneg _)
      have h := logb_nonneg one_lt_two
        (show 1 ≤ 1 + remainderMomentConstant * nu Y by
          linarith [mul_nonneg remainder_moment_constant_pos.le hnu])
      linarith
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ (offsetField Y).card * (LambertDigits.Arithmetic.Model.divisorDensity (D Y) *
          (logb 2 (1 + remainderMomentConstant * nu Y) + 3)) := by
        simpa only [mul_assoc] using hcost
      _ ≤ (8 * (((dilations (D Y)).card : ℝ) * ell Y)) *
          (LambertDigits.Arithmetic.Model.divisorDensity (D Y) *
          (logb 2 (1 + remainderMomentConstant * nu Y) + 3)) :=
        mul_le_mul_of_nonneg_right hcard hbudget
      _ = _ := by ring

set_option pp.proofs false in
#print remainder_entropy_cost_le
set_option pp.proofs false in
#print real_remainder_mean_le_nu
set_option pp.proofs false in
#print remainder_entropy_cost_tendsto
#print axioms real_remainder_mean_le_nu
#print axioms remainder_entropy_cost_le
#print axioms remainder_entropy_cost_tendsto

end RemainderParameters
end LambertDigits.Examples.Poisson
