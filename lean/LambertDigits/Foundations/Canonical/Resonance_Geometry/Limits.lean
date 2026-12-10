import LambertDigits.Foundations.Canonical.Resonance_Geometry.Parameter

/-!
# The second limit in the resonance proof

The true fixed-parameter exceptional errors vanish against every fixed
exponential. The later N-scale adapters are proved for fixed L; no limits
are exchanged.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Resonance.Geometry
namespace Parameter

/-- The factorial-tail base tends to zero for the actual floor buffer. -/
theorem rho1_base_tendsto_zero {ε : ℝ} {t r : ℕ}
    (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) :
    Tendsto (fun L : ℕ => Real.exp 1 * (1 + Real.log (level L : ℝ)) /
      (buffer ε t r L + 1)) atTop (𝓝 0) := by
  have hs := slope_pos hε ht hr
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun L : ℕ => (buffer ε t r L : ℝ) / (L : ℝ))
      atTop (𝓝 (slope ε t r)) := by
    exact (tendsto_nat_floor_mul_div_atTop hs.le).comp hcast
  have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun L : ℕ => ((buffer ε t r L : ℝ) + 1) / L)
      atTop (𝓝 (slope ε t r)) := by
    simpa only [add_div, add_zero] using hfloor.add hinv
  have hlog : Tendsto (fun L : ℕ => Real.log (L : ℝ) / (L : ℝ))
      atTop (𝓝 0) := by
    simpa only [pow_one, Real.rpow_neg_one, div_eq_mul_inv] using
      LambertDigits.Resonance.ZeroBlocks.log_power_mul_negative_rpow_tendsto_zero 1 (by norm_num : (0 : ℝ) < 1)
  have hnum : Tendsto (fun L : ℕ => Real.exp 1 *
      ((1 : ℝ) / L + 4 * (Real.log (L : ℝ) / L))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hinv.add (hlog.const_mul 4)).const_mul (Real.exp 1)
  have hquot := hnum.div hden hs.ne'
  simp only [zero_div] at hquot
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  dsimp
  rw [level_eq_fourth_power, Nat.cast_pow, Real.log_pow]
  norm_num
  field_simp
  <;> ring

/-- The actual rho1 is eventually smaller than every fixed exponential. -/
theorem rho1_eventually_le_exp {ε : ℝ} {t r : ℕ}
    (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, rho1 ε t r L ≤ Real.exp (-a * (L : ℝ)) := by
  have hs := slope_pos hε ht hr
  have hbase := (rho1_base_tendsto_zero hε ht hr).eventually
    (gt_mem_nhds (Real.exp_pos (-a / slope ε t r)))
  filter_upwards [hbase] with L hL
  have hbase0 : 0 ≤ Real.exp 1 * (1 + Real.log (level L : ℝ)) /
      (buffer ε t r L + 1) := by
    have hlog := Real.log_natCast_nonneg (level L)
    positivity
  have hq := (slope_mul_lt_buffer_succ ε t r L).le
  have hq' : slope ε t r * (L : ℝ) ≤ ((buffer ε t r L + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hq
  have hneg : -a / slope ε t r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hmul := mul_le_mul_of_nonpos_right hq' hneg
  have he : (((buffer ε t r L + 1 : ℕ) : ℝ) * (-a / slope ε t r)) ≤ -a * L := by
    calc
      _ ≤ (slope ε t r * (L : ℝ)) * (-a / slope ε t r) := hmul
      _ = _ := by field_simp <;> ring
  unfold rho1
  calc
    _ ≤ (Real.exp (-a / slope ε t r)) ^ (buffer ε t r L + 1) :=
      pow_le_pow_left₀ hbase0 hL.le _
    _ = Real.exp (((buffer ε t r L + 1 : ℕ) : ℝ) * (-a / slope ε t r)) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr he

/-- Elementary quadratic domination; it does not use a simultaneous L,N limit. -/
theorem gaussian_eventually_le_exp (C : ℝ) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, Real.exp (C - b * (L : ℝ) ^ 2) ≤
      Real.exp (-a * (L : ℝ)) := by
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop 1,
    hcast.eventually_ge_atTop ((a + |C|) / b)] with L hL1 hL
  have hbl : a + |C| ≤ (L : ℝ) * b := (div_le_iff₀ hb).mp hL
  have hprod := mul_le_mul_of_nonneg_right hbl (show (0 : ℝ) ≤ L by positivity)
  have habs : |C| ≤ |C| * (L : ℝ) := by nlinarith [abs_nonneg C]
  apply Real.exp_le_exp.mpr
  nlinarith [le_abs_self C]

/-- Any superexponential nonnegative error remains negligible after multiplication
by a fixed polynomial and a fixed exponential. -/
theorem weighted_tendsto_zero_of_exp_bounds (f : ℕ → ℝ)
    (hf0 : ∀ L, 0 ≤ f L)
    (hf : ∀ a : ℝ, 0 < a → ∀ᶠ L : ℕ in atTop, f L ≤ Real.exp (-a * (L : ℝ)))
    (d : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ m * f L * Real.exp (d * (L : ℝ)))
      atTop (𝓝 0) := by
  let a : ℝ := |d| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have had : 0 < a - d := by dsimp [a]; linarith [le_abs_self d]
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ m * Real.exp (-(a - d) * (L : ℝ)))
      atTop (𝓝 0) := by
    apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (a - d) had).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop)).congr'
    exact Eventually.of_forall (fun L => by
      simp only [Function.comp_apply, Real.rpow_natCast])
  apply squeeze_zero' (Eventually.of_forall (fun L =>
    mul_nonneg (mul_nonneg (by positivity) (hf0 L)) (Real.exp_nonneg _))) _ hlim
  filter_upwards [hf a ha] with L hL
  calc
    _ ≤ (L : ℝ) ^ m * Real.exp (-a * (L : ℝ)) * Real.exp (d * (L : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity))
        (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem rho1_weighted_tendsto_zero {ε : ℝ} {t r : ℕ}
    (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) (d : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ m * rho1 ε t r L * Real.exp (d * (L : ℝ)))
      atTop (𝓝 0) :=
  weighted_tendsto_zero_of_exp_bounds (rho1 ε t r) rho1_nonneg
    (fun _ ha => rho1_eventually_le_exp hε ht hr ha) d m

theorem gaussian_weighted_tendsto_zero (C : ℝ) {b : ℝ} (hb : 0 < b)
    (d : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ m * Real.exp (C - b * (L : ℝ) ^ 2) *
      Real.exp (d * (L : ℝ))) atTop (𝓝 0) :=
  weighted_tendsto_zero_of_exp_bounds _ (fun _ => Real.exp_nonneg _)
    (fun _ ha => gaussian_eventually_le_exp C hb ha) d m

theorem rho2_weighted_tendsto_zero (d : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ m * rho2 L * Real.exp (d * (L : ℝ)))
      atTop (𝓝 0) := by
  simpa only [rho2, order, Nat.cast_pow, div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using
    gaussian_weighted_tendsto_zero 14 (by norm_num : (0 : ℝ) < 1 / 2) d m

/-- The true Bonferroni error is bounded by two explicit Gaussian terms. -/
theorem eta_le_gaussians {L : ℕ} (hL : 1 ≤ L) :
    eta L ≤ 3 * Real.exp (2 - 2 * (L : ℝ) ^ 2) +
      3 * Real.exp (0 - (999 / 10 : ℝ) * (L : ℝ) ^ 2) := by
  have he := epsilon1_le hL
  have hterm : 3 * epsilon1 L * Real.exp ((order L : ℝ) / 10) ≤
      3 * Real.exp (0 - (999 / 10 : ℝ) * (L : ℝ) ^ 2) := by
    calc
      _ ≤ 3 * Real.exp (-100 * (order L : ℝ)) * Real.exp ((order L : ℝ) / 10) := by
        gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        unfold order
        push_cast
        congr 2
        ring
  unfold eta
  have hfirst : -(2 * (order L : ℝ) - 2) = 2 - 2 * (L : ℝ) ^ 2 := by
    unfold order
    push_cast
    ring
  rw [hfirst]
  linarith

theorem eta_relative_tendsto_zero (d : ℝ) :
    Tendsto (fun L : ℕ => eta L * Real.exp (d * (L : ℝ))) atTop (𝓝 0) := by
  have h1 := (gaussian_weighted_tendsto_zero 2 (by norm_num : (0 : ℝ) < 2) d 0).const_mul 3
  have h2 := (gaussian_weighted_tendsto_zero 0 (by norm_num : (0 : ℝ) < 999 / 10) d 0).const_mul 3
  have hlim := h1.add h2
  simp only [pow_zero, one_mul, mul_zero, zero_add] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun L => mul_nonneg (eta_nonneg L)
    (Real.exp_nonneg _))) _ hlim
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h := mul_le_mul_of_nonneg_right (eta_le_gaussians hL) (Real.exp_nonneg (d * L))
  simpa only [add_mul, mul_assoc] using h

/-- The prefactor in beta is at most an explicit fixed constant times L+1. -/
theorem beta_le_linear {B t r L : ℕ} {ε H : ℝ}
    (hε : 0 ≤ ε) (ht : 0 < t) (hr : 0 < r) (hH : 0 ≤ H) :
    beta B ε H t r L ≤
      (3 * (1 + delta ε + (padding B ε : ℝ) + 6) * (1 + H)) *
        ((L : ℝ) + 1) * (rho1 ε t r L + rho2 L) := by
  have hδ : 0 ≤ delta ε := by unfold delta; positivity
  have hp : (0 : ℝ) ≤ padding B ε := Nat.cast_nonneg _
  have hb := scaled_buffer_le hε ht hr L
  have hlin : (extendedLength B ε L : ℝ) + (r : ℝ) / t * buffer ε t r L + 6 ≤
      (1 + delta ε + (padding B ε : ℝ) + 6) * ((L : ℝ) + 1) := by
    unfold extendedLength
    push_cast
    nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
  unfold beta
  have hnonneg : 0 ≤ rho1 ε t r L + rho2 L :=
    add_nonneg (rho1_nonneg L) (Real.exp_nonneg _)
  calc
    _ ≤ 3 * ((1 + delta ε + (padding B ε : ℝ) + 6) * ((L : ℝ) + 1)) *
        (1 + H) * (rho1 ε t r L + rho2 L) := by gcongr
    _ = _ := by ring

theorem beta_relative_tendsto_zero {B t r : ℕ} {ε H : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) (hH : 0 ≤ H) (d : ℝ) :
    Tendsto (fun L : ℕ => beta B ε H t r L * Real.exp (d * (L : ℝ)))
      atTop (𝓝 0) := by
  have h10 := rho1_weighted_tendsto_zero hε ht hr d 0
  have h11 := rho1_weighted_tendsto_zero hε ht hr d 1
  have h20 := rho2_weighted_tendsto_zero d 0
  have h21 := rho2_weighted_tendsto_zero d 1
  have hsum := (h11.add h21).add (h10.add h20)
  simp only [pow_one, pow_zero, one_mul, zero_add] at hsum
  let C : ℝ := 3 * (1 + delta ε + (padding B ε : ℝ) + 6) * (1 + H)
  have hlim : Tendsto (fun L : ℕ => C * ((L : ℝ) + 1) *
      (rho1 ε t r L + rho2 L) * Real.exp (d * (L : ℝ))) atTop (𝓝 0) := by
    convert hsum.const_mul C using 1
    · funext L
      ring
    · simp
  apply squeeze_zero' (Eventually.of_forall (fun L =>
    mul_nonneg (beta_nonneg hH) (Real.exp_nonneg _))) _ hlim
  exact Eventually.of_forall (fun L => mul_le_mul_of_nonneg_right
    (beta_le_linear hε.le ht hr hH) (Real.exp_nonneg _))

/-- The complete actual L-error is negligible relative to every fixed exponential,
in particular relative to exp(-(supportDensity g + epsilon/2)L). -/
theorem error_relative_tendsto_zero {B t r : ℕ} {ε H : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) (hH : 0 ≤ H) (d : ℝ) :
    Tendsto (fun L : ℕ => error B ε H t r L * Real.exp (d * (L : ℝ)))
      atTop (𝓝 0) := by
  simpa only [error, add_mul, zero_add] using
    (eta_relative_tendsto_zero d).add (beta_relative_tendsto_zero (B := B) hε ht hr hH d)

/-- The full large-prime reciprocal budget for every active subwindow. -/
theorem large_prime_sum_eventually_le {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ primeCutoff L N < p ∧ p ≤ 3 * N) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ 1 + Real.log (level L : ℝ) := by
  have huNat : 1 ≤ level L := by
    unfold level order
    exact one_le_pow₀ (one_le_pow₀ hL)
  have hu : (1 : ℝ) ≤ level L := by exact_mod_cast huNat
  filter_upwards [LambertDigits.Digits.Foundation.Resonant.primeReciprocalSum_far_eventually_le
    hu (by norm_num : (0 : ℝ) < 1)] with N hN
  intro P hP
  have hsub : P ⊆ LambertDigits.Digits.Foundation.Resonant.middleWindow (primeCutoff L N) (3 * N) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP p hp).2.1, (hP p hp).2.2⟩,
      (hP p hp).1⟩
  have hsum : (∑ p ∈ P, 1 / (p : ℝ)) ≤
      LambertDigits.Digits.Foundation.Resonant.primeReciprocalSum (primeCutoff L N) (3 * N) := by
    unfold LambertDigits.Digits.Foundation.Resonant.primeReciprocalSum
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hN' : LambertDigits.Digits.Foundation.Resonant.primeReciprocalSum (primeCutoff L N) (3 * N) ≤
      Real.log (level L : ℝ) + 1 := hN
  exact hsum.trans (by linarith)

/-- The factorial tail at the actual paper buffer is at most the actual rho1. -/
theorem factorial_tail_eventually_le_rho1 (ε : ℝ) (t r : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ primeCutoff L N < p ∧ p ≤ 3 * N) →
      (∑ p ∈ P, 1 / (p : ℝ)) ^ (buffer ε t r L + 1) /
          ((buffer ε t r L + 1).factorial : ℝ) ≤ rho1 ε t r L := by
  filter_upwards [large_prime_sum_eventually_le hL] with N hN
  intro P hP
  have hsum0 : 0 ≤ ∑ p ∈ P, 1 / (p : ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hsum := hN P hP
  have hf := LambertDigits.Digits.Foundation.Resonant.power_div_factorial_le_exp_ratio hsum0
    (by omega : 0 < buffer ε t r L + 1)
  apply hf.trans
  unfold rho1
  apply pow_le_pow_left₀ (by positivity)
  have hlog : 0 ≤ 1 + Real.log (level L : ℝ) := by
    linarith [Real.log_natCast_nonneg (level L)]
  push_cast
  gcongr

theorem primeCutoff_tendsto_atTop {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (primeCutoff L) atTop atTop := by
  have hLp : 0 < L := by omega
  have hu : (0 : ℝ) < level L := by unfold level order; positivity
  exact LambertDigits.Digits.Foundation.Resonant.primeWindowCutoff_tendsto_atTop hu

theorem smallCutoff_le_primeCutoff_eventually {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N ≤ primeCutoff L N := by
  have hLp : 0 < L := by omega
  have hu : (0 : ℝ) < level L := by unfold level order; positivity
  filter_upwards [LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff_le_rpow_eventually
    (one_div_pos.mpr hu)] with N hN
  exact Nat.le_floor hN

theorem upperCutoff_log_pos {L N : ℕ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    0 < Real.log (upperCutoff L N) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLp : 0 < L := by omega
  have hu : (0 : ℝ) < level L := by unfold level order; positivity
  unfold upperCutoff
  rw [Real.log_rpow (by linarith : (0 : ℝ) < N)]
  exact mul_pos (one_div_pos.mpr hu) (Real.log_pos hNr)

theorem rankinTilt_nonneg {L N : ℕ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    0 ≤ rankinTilt L N := by
  unfold rankinTilt
  exact div_nonneg (by norm_num) (upperCutoff_log_pos hL hN).le

/-- The literal real cutoff and literal Rankin exponent give exactly k/2. -/
theorem rankin_subtraction {L N : ℕ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    rankinTilt L N * Real.log ((N : ℝ) ^ theta L) = (order L : ℝ) / 2 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hlN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hNr).ne'
  have hk : (order L : ℝ) ≠ 0 := by unfold order; positivity
  unfold rankinTilt upperCutoff theta
  rw [Real.log_rpow hNp, Real.log_rpow hNp]
  simp only [level, Nat.cast_pow]
  field_simp
  <;> ring

/-- The actual active-prime Rankin sum is at most 14.  The comparison uses
all primes only as an upper majorant, and preserves the literal real tilt. -/
theorem rankin_prime_sum_eventually_le {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ (primeCutoff L N).primesLE →
      (∑ p ∈ P, ((p : ℝ) ^ (rankinTilt L N - 1) - (p : ℝ)⁻¹)) ≤ 14 := by
  have hA : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hA14 : Real.exp 2 - 1 < (14 : ℝ) := by
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul (1 : ℝ) 2
    rw [he]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hfull := LambertDigits.Digits.Foundation.Resonant.prime_tilt_sum_eventually_le
    (fun _ => 0) (primeCutoff L) (primeCutoff_tendsto_atTop hL) hA hA14
  filter_upwards [hfull, (primeCutoff_tendsto_atTop hL).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with N hfullN hzN hN
  intro P hP
  have hzr : (1 : ℝ) < primeCutoff L N := by exact_mod_cast (show 1 < primeCutoff L N by omega)
  have hlogz : 0 < Real.log (primeCutoff L N : ℝ) := Real.log_pos hzr
  have hzle : (primeCutoff L N : ℝ) ≤ upperCutoff L N :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hlogle : Real.log (primeCutoff L N : ℝ) ≤ Real.log (upperCutoff L N) :=
    Real.log_le_log (by linarith) hzle
  have htilt : rankinTilt L N ≤ 2 / Real.log (primeCutoff L N : ℝ) := by
    unfold rankinTilt
    exact div_le_div_of_nonneg_left (by norm_num) hlogz hlogle
  have htilt0 : 0 ≤ 2 / Real.log (primeCutoff L N : ℝ) := by positivity
  have hsub : P ⊆ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (primeCutoff L N) := by
    intro p hp
    obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp (hP hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hpz⟩, hprime⟩
  have hsum : (∑ p ∈ P, ((p : ℝ) ^ (rankinTilt L N - 1) - (p : ℝ)⁻¹)) ≤
      ∑ p ∈ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (primeCutoff L N),
        ((p : ℝ) ^ (2 / Real.log (primeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹) := by
    calc
      _ ≤ ∑ p ∈ P, ((p : ℝ) ^ (2 / Real.log (primeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (hP hp)).2.one_le
        exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hpone (by linarith)) _
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
        have hh := Real.rpow_le_rpow_of_exponent_le hpone
          (show (-1 : ℝ) ≤ 2 / Real.log (primeCutoff L N : ℝ) - 1 by linarith)
        rw [Real.rpow_neg_one] at hh
        linarith
  have hfullN' : (∑ p ∈ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (primeCutoff L N),
      ((p : ℝ) ^ (2 / Real.log (primeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹)) ≤ 14 := by
    simpa only [Real.log_exp] using hfullN
  exact hsum.trans hfullN'

/-- The actual Rankin exponential at the paper cutoff is at most rho2. -/
theorem rankin_tail_eventually_le_rho2 {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ (primeCutoff L N).primesLE →
      Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (rankinTilt L N - 1) - (p : ℝ)⁻¹)) -
        rankinTilt L N * Real.log ((N : ℝ) ^ theta L)) ≤ rho2 L := by
  filter_upwards [rankin_prime_sum_eventually_le hL, eventually_ge_atTop 2] with N hsum hN
  intro P hP
  unfold rho2
  apply Real.exp_le_exp.mpr
  rw [rankin_subtraction hL hN]
  linarith [hsum P hP]

/-- The literal site window is bounded by a fixed multiple of log log N. -/
theorem window_bound {B : ℕ} {η : ℝ} (hB : 2 ≤ B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (window B η N : ℝ) ≤
      (4 / (η * Real.log (B : ℝ)) + 1) * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hd : 0 < η * Real.log (B : ℝ) := mul_pos hη (Real.log_pos hBr)
  filter_upwards [LambertDigits.Resonance.ZeroBlocks.paperLogScale_tendsto_atTop.eventually_ge_atTop 1]
    with N hN
  have hh := (Nat.ceil_lt_add_one (show 0 ≤
    4 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N / (η * Real.log (B : ℝ)) by positivity)).le
  unfold window
  calc
    _ ≤ 4 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N / (η * Real.log (B : ℝ)) + 1 := hh
    _ ≤ (4 / (η * Real.log (B : ℝ)) + 1) * LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
      simp only [div_eq_mul_inv]
      nlinarith

theorem window_div_smallCutoff_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) :
    Tendsto (fun N : ℕ => (window B η N : ℝ) / LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N)
      atTop (𝓝 0) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  simpa only [pow_one] using
    LambertDigits.Resonance.ZeroBlocks.bounded_window_power_div_smallCutoff_tendsto_zero (window B η)
      (4 / (η * Real.log (B : ℝ)) + 1) (by positivity) 1 (window_bound hB hη)

theorem window_div_nat_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) :
    Tendsto (fun N : ℕ => (window B η N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  simpa only [pow_one, Real.rpow_neg_one, div_eq_mul_inv] using
    LambertDigits.Resonance.ZeroBlocks.bounded_window_power_mul_negative_rpow_tendsto_zero (window B η)
      (4 / (η * Real.log (B : ℝ)) + 1) (by positivity) 1
      (by norm_num : (0 : ℝ) < 1) (window_bound hB hη)

theorem window_le_nat_eventually {B : ℕ} {η : ℝ} (hB : 2 ≤ B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, window B η N ≤ N := by
  filter_upwards [(window_div_nat_tendsto_zero hB hη).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), eventually_ge_atTop 1] with N hN hN1
  have hNp : (0 : ℝ) < N := by positivity
  have hh := (div_lt_iff₀ hNp).mp hN
  exact_mod_cast (show (window B η N : ℝ) ≤ N by linarith)

theorem window_lt_smallCutoff_eventually {B : ℕ} {η : ℝ} (hB : 2 ≤ B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, window B η N < LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N := by
  filter_upwards [(window_div_smallCutoff_tendsto_zero hB hη).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff_pos_eventually] with N hN hw
  have hwp : (0 : ℝ) < LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N := by exact_mod_cast hw
  have hh := (div_lt_iff₀ hwp).mp hN
  exact_mod_cast (show (window B η N : ℝ) < LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N by linarith)

/-- The literal 4 log log N cutoff eventually dominates the proven far-tail
cutoff with constant 3. The exponent is fixed before the limit. -/
theorem tailCutoff_le_window_eventually {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ window B η N := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hBpos : (0 : ℝ) < B := by linarith
  have hd : 0 < η * Real.log (B : ℝ) := mul_pos hη (Real.log_pos hBr)
  filter_upwards [LambertDigits.Digits.Foundation.Resonant.exp_farTailLogScale_le_two_log_eventually,
    LambertDigits.Resonance.ZeroBlocks.paperLogScale_tendsto_atTop.eventually_ge_atTop (3 * Real.log 2),
    eventually_ge_atTop 2] with N hfar hscale hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hfar' : LambertDigits.Digits.Foundation.Resonant.farTailLogScale N ≤
      Real.log 2 + LambertDigits.Resonance.ZeroBlocks.paperLogScale N := by
    have hh := Real.log_le_log (Real.exp_pos _) hfar
    rw [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogN.ne'] at hh
    exact hh
  unfold LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff window
  apply Nat.ceil_mono
  rw [Real.log_rpow hBpos]
  calc
    3 / (η * Real.log (B : ℝ)) * LambertDigits.Digits.Foundation.Resonant.farTailLogScale N =
        (3 * LambertDigits.Digits.Foundation.Resonant.farTailLogScale N) / (η * Real.log (B : ℝ)) := by ring
    _ ≤ 4 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N / (η * Real.log (B : ℝ)) :=
      div_le_div_of_nonneg_right (by nlinarith) hd.le

/-- First exception with both literal N-scales, on the actual signed series.
The positive exponent is the one constructed earlier.
-/
theorem exists_literal_x1_exponent {a : ℕ} {g : ℕ → ℤ}
    (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ B : ℕ, 2 ≤ B → ∀ L : ℕ,
        Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
          (LambertDigits.Resonance.ZeroBlocks.firstException (LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff N)
            (window B η N) B g (1 / (4 * (B : ℝ) ^ L))) N) atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, hx⟩ := LambertDigits.Resonance.ZeroBlocks.exists_x1_exponent hg
  refine ⟨η, hη, hη1, ?_⟩
  intro B hB L
  exact hx B hB L LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff (window B η)
    LambertDigits.Resonance.ZeroBlocks.resonanceSmallCutoff_pos_eventually
    (window_le_nat_eventually hB hη) (window_div_smallCutoff_tendsto_zero hB hη)
    (tailCutoff_le_window_eventually hB hη)

theorem literal_window_coreError_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℕ => (window B η N : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.relativeCoreError k N)
      atTop (𝓝 0) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  exact LambertDigits.Resonance.ZeroBlocks.window_power_relativeCoreError_tendsto_zero (window B η)
    (4 / (η * Real.log (B : ℝ)) + 1) (by positivity) k m (window_bound hB hη)

#print axioms exists_literal_x1_exponent
#print axioms literal_window_coreError_tendsto_zero

#print axioms rho1_eventually_le_exp
#print axioms error_relative_tendsto_zero

end Parameter
end LambertDigits.Resonance.Geometry
