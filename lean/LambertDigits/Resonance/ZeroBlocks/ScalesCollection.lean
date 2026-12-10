import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic
import LambertDigits.Resonance.ZeroBlocks.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The literal paper scales.
-/

section ModulusBounds

/-! # Elementary bounds for the exact support CRT modulus -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks

theorem supportExponent_power_le {w : ℕ} (hw : 0 < w) (p : ℕ) :
    p ^ supportExponent w p ≤ p * w ^ 2 := by
  unfold supportExponent
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (pow_ne_zero 2 (Nat.ne_of_gt hw)))

/-- Elementary product bound for the exact prime-dependent support caps. -/
theorem supportModulus_le {w : ℕ} (hw : 0 < w) :
    supportModulus w ≤ w ^ (3 * w) := by
  unfold supportModulus
  calc
    _ ≤ ∏ _p ∈ w.primesLE, w ^ 3 := by
      apply prod_le_prod'
      intro p hp
      calc
        _ ≤ p * w ^ 2 := supportExponent_power_le hw p
        _ ≤ w * w ^ 2 := Nat.mul_le_mul_right _ (Nat.mem_primesLE.mp hp).1
        _ = w ^ 3 := by ring
    _ = w ^ (3 * w.primesLE.card) := by rw [prod_const, ← pow_mul]
    _ ≤ w ^ (3 * w) :=
      Nat.pow_le_pow_right hw (Nat.mul_le_mul_left 3 (primesLE_card_le w))

theorem log_supportModulus_le {w : ℕ} (hw : 0 < w) :
    Real.log (supportModulus w : ℝ) ≤ 3 * (w : ℝ) ^ 2 := by
  have hQ : (0 : ℝ) < supportModulus w := by exact_mod_cast supportModulus_pos w
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hbound : (supportModulus w : ℝ) ≤ (w : ℝ) ^ (3 * w) := by
    exact_mod_cast supportModulus_le hw
  calc
    _ ≤ Real.log ((w : ℝ) ^ (3 * w)) := Real.log_le_log hQ hbound
    _ = 3 * (w : ℝ) * Real.log w := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 3 * (w : ℝ) * w :=
      mul_le_mul_of_nonneg_left (Real.log_le_self hwr.le) (by positivity)
    _ = _ := by ring

#print axioms supportExponent_power_le
#print axioms supportModulus_le
#print axioms log_supportModulus_le

end LambertDigits.Resonance.ZeroBlocks

end 
end ModulusBounds

section SuperpolynomialScales

/-! # The literal superpolynomial small-prime cutoff of Section

The cutoff is floor(exp(sqrt(log(log N)))). Every fixed power of log(log N)
is negligible compared with it, while the actual support CRT modulus is
N^o(1). These are the two separate scale requirements in the relative
Bonferroni comparison.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Resonance.ZeroBlocks

def paperLogScale (N : ℕ) : ℝ := Real.log (Real.log (N : ℝ))

def exponentialSqrtCutoff (x : ℝ) : ℕ := ⌊Real.exp (Real.sqrt x)⌋₊

def resonanceSmallCutoff (N : ℕ) : ℕ := exponentialSqrtCutoff (paperLogScale N)

theorem paperLogScale_tendsto_atTop : Tendsto paperLogScale atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))

theorem exponentialSqrtCutoff_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (Real.sqrt x) / 2 ≤ (exponentialSqrtCutoff x : ℝ) ∧
      (exponentialSqrtCutoff x : ℝ) ≤ Real.exp (Real.sqrt x) := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have he : (2 : ℝ) ≤ Real.exp (Real.sqrt x) :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hsqrt)
  have hf := Nat.lt_floor_add_one (Real.exp (Real.sqrt x))
  constructor
  · change Real.exp (Real.sqrt x) / 2 ≤ (⌊Real.exp (Real.sqrt x)⌋₊ : ℝ)
    linarith
  · exact Nat.floor_le (Real.exp_pos _).le

theorem exponentialSqrtCutoff_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < exponentialSqrtCutoff x := by
  have hp : (0 : ℝ) < exponentialSqrtCutoff x :=
    (div_pos (Real.exp_pos _) (by norm_num)).trans_le (exponentialSqrtCutoff_bounds hx).1
  exact_mod_cast hp

/-- Every fixed natural power is absorbed; the degree is not bounded by three. -/
theorem pow_div_exponentialSqrtCutoff_tendsto_zero (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m / (exponentialSqrtCutoff x : ℝ)) atTop (𝓝 0) := by
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m)).comp
    Real.tendsto_sqrt_atTop).const_mul 2
  simp only [Function.comp_apply, mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hpow : (Real.sqrt x) ^ (2 * m) = x ^ m := by
      rw [pow_mul, Real.sq_sqrt hx0]
    calc
      _ ≤ x ^ m / (Real.exp (Real.sqrt x) / 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hx0 _)
          (by positivity) (exponentialSqrtCutoff_bounds hx).1
      _ = 2 * ((Real.sqrt x) ^ (2 * m) * Real.exp (-Real.sqrt x)) := by
        rw [hpow, Real.exp_neg, div_div_eq_mul_div]
        ring

theorem paper_power_div_smallCutoff_tendsto_zero (m : ℕ) :
    Tendsto (fun N : ℕ => paperLogScale N ^ m / (resonanceSmallCutoff N : ℝ))
      atTop (𝓝 0) :=
  (pow_div_exponentialSqrtCutoff_tendsto_zero m).comp paperLogScale_tendsto_atTop

theorem resonanceSmallCutoff_pos_eventually :
    ∀ᶠ N : ℕ in atTop, 0 < resonanceSmallCutoff N := by
  filter_upwards [paperLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  exact exponentialSqrtCutoff_pos hN

theorem resonanceSmallCutoff_tendsto_atTop :
    Tendsto resonanceSmallCutoff atTop atTop := by
  have he := Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp paperLogScale_tendsto_atTop)
  apply tendsto_atTop.2
  intro M
  filter_upwards [he.eventually_ge_atTop (M : ℝ)] with N hN
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hN

/-- Any window bounded by a constant times the actual log-log scale works
at every fixed Bonferroni degree. -/
theorem bounded_window_power_div_smallCutoff_tendsto_zero
    (S : ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A) (m : ℕ)
    (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * paperLogScale N) :
    Tendsto (fun N : ℕ => (S N : ℝ) ^ m / (resonanceSmallCutoff N : ℝ))
      atTop (𝓝 0) := by
  have hlim := (paper_power_div_smallCutoff_tendsto_zero m).const_mul (A ^ m)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [hS] with N hSN
  calc
    _ ≤ (A * paperLogScale N) ^ m / (resonanceSmallCutoff N : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSN m)
        (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring

def resonanceSupportModulus (N : ℕ) : ℕ := supportModulus (resonanceSmallCutoff N)

theorem log_resonanceSupportModulus_bound {N : ℕ} (hN : 1 ≤ paperLogScale N) :
    Real.log (resonanceSupportModulus N : ℝ) ≤
      3 * Real.exp (2 * Real.sqrt (paperLogScale N)) := by
  have hw := exponentialSqrtCutoff_pos hN
  have hbound := (exponentialSqrtCutoff_bounds hN).2
  calc
    _ ≤ 3 * (resonanceSmallCutoff N : ℝ) ^ 2 := log_supportModulus_le hw
    _ ≤ 3 * (Real.exp (Real.sqrt (paperLogScale N))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2)
        (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- The exact prime-dependent CRT modulus grows more slowly than every
fixed positive power of N. -/
theorem log_resonanceSupportModulus_div_log_tendsto_zero :
    Tendsto (fun N : ℕ => Real.log (resonanceSupportModulus N : ℝ) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hlim := (he.comp paperLogScale_tendsto_atTop).const_mul 3
  simp only [Function.comp_apply, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))) _ hlim
  filter_upwards [paperLogScale_tendsto_atTop.eventually_ge_atTop 16,
    eventually_ge_atTop 2] with N hN hN2
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hsqrt : (4 : ℝ) ≤ Real.sqrt (paperLogScale N) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ paperLogScale N by linarith)
  have hexp : 2 * Real.sqrt (paperLogScale N) - paperLogScale N ≤
      -(1 / 2 : ℝ) * paperLogScale N := by nlinarith
  calc
    _ ≤ 3 * Real.exp (2 * Real.sqrt (paperLogScale N)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (log_resonanceSupportModulus_bound (by linarith)) hlog.le
    _ = 3 * Real.exp (2 * Real.sqrt (paperLogScale N) - paperLogScale N) := by
      rw [Real.exp_sub]
      have hh : Real.exp (paperLogScale N) = Real.log (N : ℝ) := Real.exp_log hlog
      rw [hh]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

theorem resonanceSupportModulus_le_rpow_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (resonanceSupportModulus N : ℝ) ≤ (N : ℝ) ^ ε := by
  have hsmall := log_resonanceSupportModulus_div_log_tendsto_zero.eventually (gt_mem_nhds hε)
  filter_upwards [hsmall, eventually_ge_atTop 2] with N hn hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNr
  have hb := (div_lt_iff₀ hlog).mp hn
  have hQ : (0 : ℝ) < resonanceSupportModulus N := by
    exact_mod_cast supportModulus_pos (resonanceSmallCutoff N)
  calc
    _ = Real.exp (Real.log (resonanceSupportModulus N : ℝ)) := (Real.exp_log hQ).symm
    _ ≤ Real.exp (ε * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hb.le
    _ = _ := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < N)]
      congr 1
      ring

theorem smallCutoff_le_supportModulus {w : ℕ} (hw : 2 ≤ w) :
    w ≤ supportModulus w := by
  have h2 : 2 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, Nat.prime_two⟩
  have hdiv := supportExponent_power_dvd h2
  have hle := Nat.le_of_dvd (supportModulus_pos w) hdiv
  have hgt := supportExponent_power_gt w Nat.prime_two
  have hsq : w ≤ w ^ 2 := Nat.le_pow (by decide)
  exact hsq.trans (hgt.le.trans hle)

theorem resonanceSmallCutoff_le_rpow_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (resonanceSmallCutoff N : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [resonanceSmallCutoff_tendsto_atTop.eventually_ge_atTop 2,
    resonanceSupportModulus_le_rpow_eventually hε] with N hw hQ
  exact (show (resonanceSmallCutoff N : ℝ) ≤ (resonanceSupportModulus N : ℝ) by
    exact_mod_cast smallCutoff_le_supportModulus hw).trans hQ

#print axioms paper_power_div_smallCutoff_tendsto_zero
#print axioms log_resonanceSupportModulus_div_log_tendsto_zero
#print axioms resonanceSupportModulus_le_rpow_eventually
end LambertDigits.Resonance.ZeroBlocks

end 
end SuperpolynomialScales

section SieveErrorScales

/-! # Absorbing the genuine additive sieve error

These are scale lemmas for the literal modulus and cutoff.
They do not assume a relative core comparison or a zero-block conclusion.
All powers of the window size are fixed before N tends to infinity.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Resonance.ZeroBlocks

theorem log_power_mul_negative_rpow_tendsto_zero (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ m * (N : ℝ) ^ (-a))
      atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (m : ℝ) ha).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  convert h using 1
  funext N
  simp only [Function.comp_apply, Real.rpow_natCast,
    Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]

theorem loglog_power_mul_negative_rpow_tendsto_zero (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => paperLogScale N ^ m * (N : ℝ) ^ (-a))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (log_power_mul_negative_rpow_tendsto_zero m ha)
  · filter_upwards [paperLogScale_tendsto_atTop.eventually_ge_atTop 0] with N hN
    exact mul_nonneg (pow_nonneg hN _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [paperLogScale_tendsto_atTop.eventually_ge_atTop 0] with N hN
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact pow_le_pow_left₀ hN (Real.log_le_self (Real.log_natCast_nonneg N)) m

theorem bounded_window_power_mul_negative_rpow_tendsto_zero
    (S : ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * paperLogScale N) :
    Tendsto (fun N : ℕ => (S N : ℝ) ^ m * (N : ℝ) ^ (-a))
      atTop (𝓝 0) := by
  have hlim := (loglog_power_mul_negative_rpow_tendsto_zero m ha).const_mul (A ^ m)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [hS] with N hN
  calc
    _ ≤ (A * paperLogScale N) ^ m * (N : ℝ) ^ (-a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN m)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [mul_pow]; ring

/-- The explicit probability error after summing small core patterns is
eventually at most the N^(-1/5) appearing in `lem:zero:laws`. -/
theorem core_count_error_absorbed (d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      3 * (resonanceSupportModulus N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) *
        (2 * Real.log (N : ℝ)) ^ d ≤ (N : ℝ) ^ (-1 / 5 : ℝ) := by
  have hlim := (log_power_mul_negative_rpow_tendsto_zero d
    (show (0 : ℝ) < 1 / 25 by norm_num)).const_mul (3 * (2 : ℝ) ^ d)
  simp only [mul_zero] at hlim
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall,
    resonanceSupportModulus_le_rpow_eventually (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N hsmallN hQ hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
  have hpow : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) =
      (N : ℝ) ^ (-1 / 25 : ℝ) * (N : ℝ) ^ (-1 / 5 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num
  calc
    _ ≤ 3 * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) *
        (2 * Real.log (N : ℝ)) ^ d := by gcongr
    _ = (3 * (2 : ℝ) ^ d) * Real.log (N : ℝ) ^ d *
        ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ)) := by
      rw [mul_pow]
      ring
    _ = ((3 * (2 : ℝ) ^ d) *
        (Real.log (N : ℝ) ^ d * (N : ℝ) ^ (-1 / 25 : ℝ))) *
        (N : ℝ) ^ (-1 / 5 : ℝ) := by rw [hpow]; ring
    _ ≤ 1 * (N : ℝ) ^ (-1 / 5 : ℝ) :=
      by simpa only [neg_div] using
        mul_le_mul_of_nonneg_right hsmallN.le
          (Real.rpow_nonneg hNpos.le (-1 / 5 : ℝ))
    _ = _ := one_mul _

def relativeCoreError (k N : ℕ) : ℝ :=
  8 * (k : ℝ) ^ 2 / (resonanceSmallCutoff N : ℝ) + (N : ℝ) ^ (-1 / 5 : ℝ)

/-- The additive error survives summation over all tuples, including one
inserted tail weight. No restriction on the fixed Bonferroni degree is used. -/
theorem window_power_relativeCoreError_tendsto_zero
    (S : ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A) (k m : ℕ)
    (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * paperLogScale N) :
    Tendsto (fun N : ℕ => (S N : ℝ) ^ m * relativeCoreError k N)
      atTop (𝓝 0) := by
  have hfirst := (bounded_window_power_div_smallCutoff_tendsto_zero S A hA m hS).const_mul
    (8 * (k : ℝ) ^ 2)
  have hsecond := bounded_window_power_mul_negative_rpow_tendsto_zero S A hA m
    (show (0 : ℝ) < 1 / 5 by norm_num) hS
  have h := hfirst.add hsecond
  simp only [mul_zero, zero_add] at h
  convert h using 1
  funext N
  dsimp [relativeCoreError]
  simp only [neg_div]
  ring

#print axioms core_count_error_absorbed
#print axioms window_power_relativeCoreError_tendsto_zero
end LambertDigits.Resonance.ZeroBlocks

end 
end SieveErrorScales

#check @LambertDigits.Resonance.ZeroBlocks.paper_power_div_smallCutoff_tendsto_zero
#check @LambertDigits.Resonance.ZeroBlocks.resonanceSupportModulus_le_rpow_eventually
#check @LambertDigits.Resonance.ZeroBlocks.core_count_error_absorbed
#check @LambertDigits.Resonance.ZeroBlocks.window_power_relativeCoreError_tendsto_zero
