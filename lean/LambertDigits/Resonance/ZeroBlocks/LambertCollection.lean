import LambertDigits.Digits.Foundation.Vendored.Prime.MertensSecond
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AEB4Constants
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AEB4Finite
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AEB4Scales
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ARankinParameters
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ARegularityDecay
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASieveAdapter
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ActualPrimeTails
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BernoulliPoisson
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FixedTupleSieve
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PositiveSeries
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PrimeModulusScale
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PrimeWindowScale
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveCoreWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveEulerComparison
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveTupleGeometry
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightSeries
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.TiltPrimeBound
import LambertDigits.Resonance.ZeroBlocks.SieveVariable
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.NonNormal
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Existing complete Lambert chain in a single compilation unit

This module combines three source bodies and collects their imports
at the beginning. Explicit section closures preserve the local scopes
of the original files.
-/

section LambertSieveCollection

/-! # The base-four proof components

The components occur in dependency order, with separate local
opening and option scopes.
-/

section SieveSource_SieveEulerScale

/-! # Uniform elementary Euler errors at the cubic small-prime cutoff -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem selected_prime_reciprocal_le {T z : ℕ} {D : Finset ℕ}
    (hT : 0 < T) (hD : D ⊆ middleWindow T z) :
    (∑ p ∈ D, (p : ℝ)⁻¹) ≤ (D.card : ℝ) / T := by
  calc
    _ ≤ ∑ _p ∈ D, (T : ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hTp := (mem_Ioc.mp (mem_filter.mp (hD hp)).1).1
      exact inv_anti₀ (by exact_mod_cast hT) (by exact_mod_cast hTp.le)
    _ = _ := by simp [div_eq_mul_inv]

theorem tupleSelected_card_le {u : Finset ℕ} {d : u → Finset ℕ} {cap : ℕ}
    (hd : ArithmeticSieveData.DisjointPattern u d) (hcap : ∀ j, (d j).card ≤ cap) :
    (tupleSelected u d).card ≤ u.card * cap := by
  rw [card_tupleSelected u d hd]
  calc
    _ ≤ ∑ _j : u, cap := sum_le_sum (fun j _hj => hcap j)
    _ = _ := by simp

theorem prime_euler_log_error_le {T z r R cap : ℕ} {D : Finset ℕ}
    (hT : 0 < T) (hD : D ⊆ middleWindow T z) (hr : r ≤ R)
    (hcard : D.card ≤ r * cap) :
    2 * (r : ℝ)^2 * (∑ p ∈ middleWindow T z, (p : ℝ)⁻¹^2) +
      2 * (r : ℝ) * (∑ p ∈ D, (p : ℝ)⁻¹) ≤
        2 * (R : ℝ)^2 * (1 + cap) / T := by
  have hsq : (∑ p ∈ middleWindow T z, (p : ℝ)⁻¹^2) ≤ (1 : ℝ) / T := by
    simpa only [one_div, inv_pow] using prime_square_tail_le (z := z) hT
  have hsel := selected_prime_reciprocal_le hT hD
  have hcard' : (D.card : ℝ) ≤ (r : ℝ) * cap := by exact_mod_cast hcard
  have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr
  calc
    _ ≤ 2 * (r : ℝ)^2 * ((1 : ℝ) / T) +
        2 * (r : ℝ) * (((r : ℝ) * cap) / T) := by
      gcongr
      exact hsel.trans (div_le_div_of_nonneg_right hcard' (Nat.cast_nonneg T))
    _ = 2 * (r : ℝ)^2 * (1 + cap) / T := by ring
    _ ≤ _ := by gcongr

theorem cubic_euler_log_error_le {ell C E : ℝ} {T cap R : ℕ}
    (hell : 1 ≤ ell) (hC : 0 ≤ C) (hT : ell^3 ≤ T) (hcap : (cap : ℝ) ≤ C * ell)
    (hE : E ≤ 2 * (R : ℝ)^2 * (1 + cap) / T) :
    E ≤ (2 * (R : ℝ)^2 * (1 + C)) / ell^2 := by
  have hell0 : 0 < ell := by linarith
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (pow_pos hell0 3) hT
  calc
    E ≤ 2 * (R : ℝ)^2 * (1 + cap) / T := hE
    _ ≤ 2 * (R : ℝ)^2 * ((1 + C) * ell) / ell^3 := by
      apply div_le_div₀ (by positivity) _ (pow_pos hell0 3) hT
      gcongr
      nlinarith
    _ = _ := by field_simp

theorem euler_relative_error_le_inverse_scale {ell E C ε εmax : ℝ}
    (hell : 1 ≤ ell) (hC : 0 ≤ C) (hCell : C ≤ ell) (hE0 : 0 ≤ E)
    (hE : E ≤ C / ell^2) (hε : 0 ≤ ε) (hεmax : ε ≤ εmax) :
    (ε + 1) * (Real.exp E - 1) ≤ (2 * (εmax + 1) * C) / ell := by
  have hell0 : 0 < ell := by linarith
  have hεmax0 : 0 ≤ εmax := hε.trans hεmax
  have hellsq : ell ≤ ell^2 := by nlinarith
  have hE1 : E ≤ 1 := hE.trans ((div_le_one (pow_pos hell0 2)).mpr (hCell.trans hellsq))
  have he : Real.exp E - 1 ≤ 2 * E := by
    have hh := Real.abs_exp_sub_one_le (show |E| ≤ 1 by rwa [abs_of_nonneg hE0])
    rw [abs_of_nonneg hE0] at hh
    exact (le_abs_self _).trans hh
  calc
    _ ≤ (εmax + 1) * (2 * (C / ell^2)) := by
      apply mul_le_mul (by linarith) (he.trans (by gcongr))
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hE0)) (by linarith)
    _ = (2 * (εmax + 1) * C) / ell^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hell0 hellsq

theorem smallHeightModulus_coprime_prime {T E p : ℕ} (hp : Nat.Prime p) (hTp : T < p) :
    Nat.Coprime (smallHeightModulus T E) p := by
  unfold smallHeightModulus
  apply Nat.Coprime.prod_left
  intro q hq
  have hq' := mem_smallPrimeWindow.mp hq
  exact ((Nat.coprime_primes hq'.1 hp).mpr (by omega)).pow_left E

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SieveEulerScale

section SieveSource_SieveRemainderDecay

/-!
# Explicit fixed-order sieve remainders tend to zero

The CRT modulus is the actual cubic-cutoff product proved subpolynomial in
PrimeModulusScale.  The order, logarithmic degree and sieve-level exponent
are fixed before N tends to infinity.  Both ordinary and marked patterns
are covered; the marked exponent is supplied separately.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

def sieveLogFactor (N : ℕ) : ℝ := 1 + Real.log (N : ℝ)

def sieveAbsolute (N : ℕ) (C σ : ℝ) (r : ℕ) : ℝ :=
  C * (N : ℝ) ^ σ * sieveLogFactor N ^ r

def sieveNormalizedRemainder (N : ℕ) (C σ : ℝ) (r : ℕ) : ℝ :=
  (2 * (cubicPrimeModulus N : ℝ) / N) * sieveAbsolute N C σ r

theorem sieveLogFactor_one_le (N : ℕ) : 1 ≤ sieveLogFactor N := by
  unfold sieveLogFactor
  linarith [Real.log_natCast_nonneg N]

theorem sieveAbsolute_nonneg (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (σ : ℝ) (r : ℕ) :
    0 ≤ sieveAbsolute N C σ r := by
  unfold sieveAbsolute
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) σ))
    (pow_nonneg (le_trans (by norm_num) (sieveLogFactor_one_le N)) r)

theorem sieveNormalizedRemainder_nonneg (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (σ : ℝ) (r : ℕ) :
    0 ≤ sieveNormalizedRemainder N C σ r :=
  mul_nonneg (by positivity) (sieveAbsolute_nonneg N hC σ r)

theorem logFactor_div_rpow_tendsto_zero (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => sieveLogFactor N ^ k / (N : ℝ) ^ δ) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).tendsto_div_nhds_zero
  have hlim := (hh.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul ((2 : ℝ) ^ k)
  simp only [mul_zero, Function.comp_apply, Real.rpow_natCast] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    exact div_nonneg (pow_nonneg (le_trans (by norm_num) (sieveLogFactor_one_le N)) k)
      (Real.rpow_nonneg (Nat.cast_nonneg N) δ))) _ hlim
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1] with N hN
  have hp : sieveLogFactor N ^ k ≤ ((2 : ℝ) * Real.log (N : ℝ)) ^ k :=
    pow_le_pow_left₀ (by have := sieveLogFactor_one_le N; linarith)
      (by unfold sieveLogFactor; linarith) k
  calc
    _ ≤ ((2 : ℝ) * Real.log (N : ℝ)) ^ k / (N : ℝ) ^ δ :=
      div_le_div_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg N) δ)
    _ = _ := by rw [mul_pow]; ring

theorem modulus_logFactor_div_rpow_tendsto_zero (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (cubicPrimeModulus N : ℝ) * sieveLogFactor N ^ k /
      (N : ℝ) ^ δ) atTop (𝓝 0) := by
  have hhalf : 0 < δ / 2 := by linarith
  have hh := (cubicPrimeModulus_div_rpow_tendsto_zero hhalf).mul
    (logFactor_div_rpow_tendsto_zero k hhalf)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hNr]
    congr 1
    ring
  rw [div_mul_div_comm, hp]

/-- The scalar envelope includes the complete product cutoff power. -/
theorem sieve_envelope_tendsto_zero (C σ θ : ℝ) (order degree : ℕ)
    (hgap : σ + (order : ℝ) * θ < 1) :
    Tendsto (fun N : ℕ => C * (cubicPrimeModulus N : ℝ) *
      (N : ℝ) ^ (σ + (order : ℝ) * θ - 1) * sieveLogFactor N ^ degree)
      atTop (𝓝 0) := by
  have hg : 0 < 1 - (σ + (order : ℝ) * θ) := by linarith
  have hh := (modulus_logFactor_div_rpow_tendsto_zero degree hg).const_mul C
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : σ + (order : ℝ) * θ - 1 = -(1 - (σ + (order : ℝ) * θ)) := by ring
  rw [he, Real.rpow_neg hNr.le]
  ring

theorem sieve_remainder_product_identity {N : ℕ} (hN : 0 < N)
    (C A σ θ : ℝ) (order rawOrder : ℕ) :
    ((A * sieveLogFactor N) * (N : ℝ) ^ θ) ^ order *
      sieveNormalizedRemainder N C σ rawOrder =
    (2 * C * A ^ order) * (cubicPrimeModulus N : ℝ) *
      (N : ℝ) ^ (σ + (order : ℝ) * θ - 1) *
      sieveLogFactor N ^ (order + rawOrder) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : ((N : ℝ) ^ θ) ^ order = (N : ℝ) ^ ((order : ℝ) * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    congr 1
    ring
  have he : (N : ℝ) ^ (σ + (order : ℝ) * θ - 1) =
      (N : ℝ) ^ σ * (N : ℝ) ^ ((order : ℝ) * θ) / N := by
    rw [Real.rpow_sub hNr, Real.rpow_one, Real.rpow_add hNr]
  unfold sieveNormalizedRemainder sieveAbsolute
  rw [mul_pow, mul_pow, hp, he, pow_add]
  ring

theorem sieve_remainder_product_tendsto_zero (C A σ θ : ℝ) (order rawOrder : ℕ)
    (hgap : σ + (order : ℝ) * θ < 1) :
    Tendsto (fun N : ℕ => ((A * sieveLogFactor N) * (N : ℝ) ^ θ) ^ order *
      sieveNormalizedRemainder N C σ rawOrder) atTop (𝓝 0) := by
  apply (sieve_envelope_tendsto_zero (2 * C * A ^ order) σ θ order
    (order + rawOrder) hgap).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (sieve_remainder_product_identity (by omega) C A σ θ order rawOrder).symm

end
end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SieveRemainderDecay

section SieveSource_AUniformSieve

/-!
# Uniform A sieve allowances and actual pattern-remainder decay

The classical input is a literal fixed-tuple count with the fundamental
lemma's fixed exponential error, a vanishing Euler comparison, and the
absolute `N^σ (1+log N)^r` remainder.  The normalized uniform error and every
power of the actual product-family count are derived here.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aFundamentalError (u σ : ℝ) (r : ℕ) : ℝ :=
  1024 * Real.exp (9 * (r : ℝ) - u * σ)

noncomputable def aSieveRelative (N : ℕ) (u σ K : ℝ) (r : ℕ) : ℝ :=
  aFundamentalError u σ r + K / farTailLogScale N

noncomputable def aNormalizedRelative (N : ℕ) (u σ K : ℝ) (R : ℕ) : ℝ :=
  aSieveRelative N u σ K R + (aSieveRelative N u σ K R + 1) *
    (2 * (cubicPrimeModulus N : ℝ) / N)

theorem aFundamentalError_pos (u σ : ℝ) (r : ℕ) : 0 < aFundamentalError u σ r := by
  unfold aFundamentalError
  positivity

theorem aSieveRelative_nonneg (N : ℕ) (u σ : ℝ) {K : ℝ} (hK : 0 ≤ K) (r : ℕ) :
    0 ≤ aSieveRelative N u σ K r := by
  unfold aSieveRelative
  exact add_nonneg (aFundamentalError_pos u σ r).le
    (div_nonneg hK (farTailLogScale_nonneg N))

theorem aSieveRelative_mono (N : ℕ) (u σ K : ℝ) {s R : ℕ} (hs : s ≤ R) :
    aSieveRelative N u σ K s ≤ aSieveRelative N u σ K R := by
  unfold aSieveRelative aFundamentalError
  gcongr

theorem aNormalizedRelative_tendsto (u σ K : ℝ) (R : ℕ) :
    Tendsto (fun N => aNormalizedRelative N u σ K R) atTop (𝓝 (aFundamentalError u σ R)) := by
  have hsmall := farTailLogScale_tendsto_atTop.inv_tendsto_atTop.const_mul K
  simp only [mul_zero] at hsmall
  have hrel : Tendsto (fun N => aSieveRelative N u σ K R) atTop (𝓝 (aFundamentalError u σ R)) := by
    simpa only [aSieveRelative, div_eq_mul_inv, add_zero, Pi.inv_apply] using tendsto_const_nhds.add hsmall
  have hQ : Tendsto (fun N => (cubicPrimeModulus N : ℝ) / N) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using cubicPrimeModulus_div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1)
  have hlim := hrel.add ((hrel.add_const 1).mul (hQ.const_mul 2))
  simpa only [aNormalizedRelative, mul_zero, add_zero, mul_div_assoc] using hlim

theorem aNormalizedRelative_eventually_le_twice (u σ K : ℝ) (R : ℕ) :
    ∀ᶠ N in atTop, aNormalizedRelative N u σ K R ≤ 2 * aFundamentalError u σ R := by
  exact ((aNormalizedRelative_tendsto u σ K R).eventually
    (gt_mem_nhds (by linarith [aFundamentalError_pos u σ R]))).mono (fun N hN => hN.le)

theorem fixedTupleSieve_to_a_normalized {N J T z cap R : ℕ} {cut u σ K : ℝ}
    (H : FixedTupleSieve N (cubicPrimeModulus N) (Ioc 0 J) (middleWindow T z) cap R cut
      (aSieveRelative N u σ K) (sieveAbsolute N K σ))
    (hN : 2 * cubicPrimeModulus N ≤ N) (hJT : J ≤ T) (hK : 0 ≤ K) :
    ∀ a ∈ range (cubicPrimeModulus N), ∀ s ≤ R,
      (aAPData N (cubicPrimeModulus N) a (cubicPrimeModulus_pos N) hN J T z cap cut hJT).RawExactPatternEstimate
        s (aNormalizedRelative N u σ K R) (sieveNormalizedRemainder N K σ R) := by
  apply fixedTupleSieve_to_a_raw_uniform H (cubicPrimeModulus_pos N) hN hJT
    (fun s hs => aSieveRelative_nonneg N u σ hK s)
    (fun s hs => sieveAbsolute_nonneg N hK σ s)
  · intro s hs
    have hm := aSieveRelative_mono N u σ K hs
    unfold aNormalizedRelative
    exact add_le_add hm (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro s hs
    unfold sieveNormalizedRemainder sieveAbsolute
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (sieveLogFactor_one_le N) hs)
      (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg N) σ))

theorem farTailLogScale_le_three_logFactor {N : ℕ} (hN : 0 < N) :
    farTailLogScale N ≤ 3 * sieveLogFactor N := by
  have he := exp_farTailLogScale_le hN
  have hExpLower := Real.add_one_le_exp (farTailLogScale N)
  have hlog := Real.log_natCast_nonneg N
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  unfold sieveLogFactor
  linarith

theorem a_pattern_remainder_tendsto_zero (J : ℕ → ℕ) {A K σ θ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (s R : ℕ) (hgap : σ + (s : ℝ) * θ < 1)
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    Tendsto (fun N => ((J N : ℝ) * (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ s *
      sieveNormalizedRemainder N K σ R) atTop (𝓝 0) := by
  have hlim := sieve_remainder_product_tendsto_zero K (3 * A) σ θ s R hgap
  apply squeeze_zero' (Eventually.of_forall (fun N => mul_nonneg (by positivity)
    (sieveNormalizedRemainder_nonneg N hK σ R))) _ hlim
  filter_upwards [hJ, eventually_ge_atTop 1] with N hj hN
  have hj' : (J N : ℝ) ≤ (3 * A) * sieveLogFactor N := by
    have hh := mul_le_mul_of_nonneg_left (farTailLogScale_le_three_logFactor (N := N) (by omega)) hA
    nlinarith
  have hcut : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) θ)
  apply mul_le_mul_of_nonneg_right _ (sieveNormalizedRemainder_nonneg N hK σ R)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul hj' hcut (by positivity) (by
    exact mul_nonneg (mul_nonneg (by norm_num) hA) (le_trans (by norm_num) (sieveLogFactor_one_le N)))

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_AUniformSieve

section SieveSource_FundamentalWeightInput

/-!
# A purely finite classical fundamental-lemma input

The remaining classical input has no arithmetic progression, residue,
sample, pattern count or moment. It is the existence of two universally
valid sieve weights, supported on squarefree products up to their level,
with the classical Euler-product main-sum bounds.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

def FiniteFundamentalSieve (P : Finset ℕ) (ρ : ℕ → ℕ) (ε Z : ℝ) : Prop :=
  ∃ lo hi : Finset ℕ → ℝ,
    IsLowerFiniteSieve P lo ∧ IsUpperFiniteSieve P hi ∧
    (∀ S ⊆ P, |lo S| ≤ 1) ∧ (∀ S ⊆ P, |hi S| ≤ 1) ∧
    (∀ S ⊆ P, Z < (∏ p ∈ S, p : ℕ) → lo S = 0) ∧
    (∀ S ⊆ P, Z < (∏ p ∈ S, p : ℕ) → hi S = 0) ∧
    (1 - ε) * (∏ p ∈ P, (1 - (ρ p : ℝ) / p)) ≤
      (∑ S ∈ P.powerset, lo S * ∏ p ∈ S, ((ρ p : ℝ) / p)) ∧
    (∑ S ∈ P.powerset, hi S * ∏ p ∈ S, ((ρ p : ℝ) / p)) ≤
      (1 + ε) * (∏ p ∈ P, (1 - (ρ p : ℝ) / p))

noncomputable def selectedMultiplicity (r : ℕ) (D : Finset ℕ) (p : ℕ) : ℕ :=
  if p ∈ D then 1 else r

theorem PrimePatternGeometry.hasFundamentalWeights_iff (G : PrimePatternGeometry) (ε Z : ℝ) :
    G.HasFundamentalWeights ε Z ↔
      FiniteFundamentalSieve G.primes (selectedMultiplicity G.shifts.card G.selected) ε Z := Iff.rfl

/-- Specialized classical fundamental-lemma weights in the literal prime
windows. The finite-dimensional rate is the usual K=2 rate 2^10 exp(9r-s).
The selection D may be arbitrary: the analytic dimension bound only uses
selectedMultiplicity ≤ r. This remains an explicit named hypothesis. -/
def FundamentalPrimeWeightScheme : Prop :=
  ∀ (u σ : ℝ) (R : ℕ), 0 < u → 0 < σ →
    9 * (R : ℝ) + 1 ≤ u * σ →
    ∀ᶠ N in atTop, ∀ r, 1 ≤ r → r ≤ R →
      ∀ D ⊆ middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N),
        FiniteFundamentalSieve
          (middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N))
          (selectedMultiplicity r D) (aFundamentalError u σ r) ((N : ℝ)^σ)

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_FundamentalWeightInput

section SieveSource_SieveFiniteAssembly

/-! # Actual ordinary tuple counts, including order zero, from finite weights -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def sieveUniformEulerError (T R cap : ℕ) : ℝ :=
  2 * (R : ℝ)^2 * (1 + cap) / T

theorem sieveUniformEulerError_nonneg (T R cap : ℕ) :
    0 ≤ sieveUniformEulerError T R cap := by unfold sieveUniformEulerError; positivity

theorem fixedTupleSieve_of_fundamental_weights
    {N Q J T z cap R : ℕ} {cut Z : ℝ} (ε : ℕ → ℝ)
    (hQ : 0 < Q) (hT : 0 < T) (hJT : J ≤ T) (hlarge : 2 * R ≤ T)
    (hcop : ∀ p ∈ middleWindow T z, Nat.Coprime Q p)
    (hε : ∀ r ≤ R, 0 ≤ ε r) (hZ : 1 ≤ Z)
    (H : ∀ r, 1 ≤ r → r ≤ R → ∀ D ⊆ middleWindow T z,
      FiniteFundamentalSieve (middleWindow T z) (selectedMultiplicity r D) (ε r) Z) :
    FixedTupleSieve N Q (Ioc 0 J) (middleWindow T z) cap R cut
      (fun r => ε r + (ε r + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1))
      (fun r => Z * Real.exp ((r : ℝ) * ∑ p ∈ middleWindow T z, (p : ℝ)⁻¹)) := by
  intro a _ha r hr u hu d hd hg
  obtain ⟨huJ, hur⟩ := mem_powersetCard.mp hu
  have hP : ∀ p ∈ middleWindow T z, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have hsub : ∀ j : u, d j ⊆ middleWindow T z := fun j => (hd j).1
  have hsmall : ∀ j ∈ u, ∀ p ∈ middleWindow T z, j < p := by
    intro j hj p hp
    have hjJ := (mem_Ioc.mp (huJ hj)).2
    have hpT := (mem_Ioc.mp (mem_filter.mp hp).1).1
    omega
  have hnonneg : 0 ≤ ε r + (ε r + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1) := by
    have he := Real.one_le_exp_iff.mpr (sieveUniformEulerError_nonneg T R cap)
    have hεr := hε r hr
    positivity
  by_cases hr0 : r = 0
  · have hu0 : u = ∅ := card_eq_zero.mp (hur.trans hr0)
    subst u
    have hc : exactPatternCount N Q a (middleWindow T z) ∅ d = (apClass N Q a).card := by
      simp [exactPatternCount]
    have hm : (∏ j : (∅ : Finset ℕ), coreWeight (middleWindow T z) (d j)) = 1 := by simp
    rw [hc, hm, hr0]
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    have hcard := (apClass_card_error (N := N) (a := a) hQ).le
    have hmain : 0 ≤ (N : ℝ) / Q *
        (ε 0 + (ε 0 + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1)) :=
      mul_nonneg (by positivity) (by simpa only [hr0] using hnonneg)
    linarith
  · have hr1 : 1 ≤ r := by omega
    have hrU : 1 ≤ u.card := by omega
    have hD : tupleSelected u d ⊆ middleWindow T z := by
      intro p hp
      obtain ⟨j, hj⟩ := (mem_tupleSelected_iff u d p).mp hp
      exact hsub j hj
    have hw : (primePatternOfTuple Q a u (middleWindow T z) d hQ hP hsub hsmall hcop).HasFundamentalWeights
        (ε r) Z := by
      apply (PrimePatternGeometry.hasFundamentalWeights_iff _ _ _).mpr
      simpa only [primePatternOfTuple, hur] using H r hr1 hr (tupleSelected u d) hD
    have hlargeU : ∀ p ∈ middleWindow T z, 2 * u.card ≤ p := by
      intro p hp
      have hpT := (mem_Ioc.mp (mem_filter.mp hp).1).1
      omega
    have hc := exactPatternCount_of_tuple_weights N Q a u (middleWindow T z) d hQ hP hsub
      hsmall hcop hg (hε r hr) (by linarith : 0 ≤ Z) hrU hlargeU hw
    have hcard := tupleSelected_card_le hg (fun j => (hd j).2.1)
    have he := prime_euler_log_error_le hT hD (show u.card ≤ R by omega) hcard
    have hm : 0 ≤ ∏ j : u, coreWeight (middleWindow T z) (d j) :=
      prod_nonneg fun j _hj => coreWeight_nonneg (fun p hp => (hP p hp).one_lt.le)
    apply hc.trans
    rw [hur]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by linarith [hε r hr])
    apply sub_le_sub_right
    exact Real.exp_le_exp.mpr (by simpa only [hur, sieveUniformEulerError] using he)

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SieveFiniteAssembly

section SieveSource_LogCutoffScale

/-!
# Exact logarithmic asymptotics for the rounded research cutoffs

All floor errors and the replacement of loglog N by the positive research
scale are proved explicitly. These lemmas have no prime-number input.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Filter
open scoped Topology

theorem log_nat_tendsto_atTop :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_sub_log_tendsto_of_div {f g : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun N => f N / g N) atTop (𝓝 a))
    (hf : ∀ᶠ N in atTop, 0 < f N) (hg : ∀ᶠ N in atTop, 0 < g N) :
    Tendsto (fun N => Real.log (f N) - Real.log (g N)) atTop (𝓝 (Real.log a)) := by
  apply (h.log ha.ne').congr'
  filter_upwards [hf, hg] with N hN hN'
  exact Real.log_div hN.ne' hN'.ne'

theorem log_floor_rpow_div_log_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 a) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlim := log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 2)
  simp only [mul_zero] at hlim
  have hdelta : Tendsto (fun N : ℕ => a -
      Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hlim
    · filter_upwards [hp.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with N hP hN
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hlog := Real.log_pos hNr
      have hf : (0 : ℝ) < (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by
        exact_mod_cast (show 0 < ⌊(N : ℝ) ^ a⌋₊ from lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_floor hP))
      have hb := Real.log_le_log hf (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) a))
      rw [Real.log_rpow (by linarith : (0 : ℝ) < N)] at hb
      exact sub_nonneg.mpr ((div_le_iff₀ hlog).mpr hb)
    · filter_upwards [hp.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with N hP hN
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hlog := Real.log_pos hNr
      have hfl := (Nat.lt_floor_add_one ((N : ℝ) ^ a)).le
      have hhalf : (N : ℝ) ^ a / 2 ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by linarith
      have hPow : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos (by linarith) _
      have hb := Real.log_le_log (half_pos hPow) hhalf
      rw [Real.log_div hPow.ne' (by norm_num), Real.log_rpow (by linarith : (0 : ℝ) < N)] at hb
      change a - Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) / Real.log (N : ℝ) ≤
        Real.log 2 * (Real.log (N : ℝ))⁻¹
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hlog).mpr
      rw [sub_mul, div_mul_cancel₀ _ hlog.ne']
      linarith
  have hh := (tendsto_const_nhds (x := a)).sub hdelta
  simpa only [sub_zero, sub_sub_cancel] using hh

theorem loglog_floor_rpow_sub_loglog_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) -
      Real.log (Real.log (N : ℝ))) atTop (𝓝 (Real.log a)) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  apply log_sub_log_tendsto_of_div ha (log_floor_rpow_div_log_tendsto ha)
  · filter_upwards [hp.eventually_ge_atTop 2] with N hN
    have hfloor : (2 : ℝ) ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hN
    exact Real.log_pos (by linarith)
  · exact log_nat_tendsto_atTop.eventually_gt_atTop 0

theorem exp_farTailLogScale_div_log_tendsto_one :
    Tendsto (fun N : ℕ => Real.exp (farTailLogScale N) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hlim := log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (1 + Real.log 3)
  simp only [mul_zero] at hlim
  have hdelta : Tendsto (fun N : ℕ =>
      Real.exp (farTailLogScale N) / Real.log (N : ℝ) - 1) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hlim
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hb : (N : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * N + 1)
      have hh := Real.log_le_log (by linarith : (0 : ℝ) < N) hb
      rw [exp_farTailLogScale]
      exact sub_nonneg.mpr ((le_div_iff₀ (Real.log_pos hNr)).mpr (by linarith))
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hb := exp_farTailLogScale_le (show 0 < N by omega)
      change Real.exp (farTailLogScale N) / Real.log (N : ℝ) - 1 ≤
        (1 + Real.log 3) * (Real.log (N : ℝ))⁻¹
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.log_pos hNr)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (Real.log_pos hNr).ne', one_mul]
      linarith
  have hh := hdelta.add_const 1
  simpa only [zero_add, sub_add_cancel] using hh

theorem farTailLogScale_sub_loglog_tendsto_zero :
    Tendsto (fun N : ℕ => farTailLogScale N - Real.log (Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hh := log_sub_log_tendsto_of_div (by norm_num : (0 : ℝ) < 1)
    exp_farTailLogScale_div_log_tendsto_one
    (Eventually.of_forall (fun N => Real.exp_pos (farTailLogScale N)))
    (log_nat_tendsto_atTop.eventually_gt_atTop 0)
  simpa only [Real.log_exp, Real.log_one] using hh

theorem loglog_floor_rpow_sub_scale_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) - farTailLogScale N)
      atTop (𝓝 (Real.log a)) := by
  have hh := (loglog_floor_rpow_sub_loglog_tendsto ha).sub farTailLogScale_sub_loglog_tendsto_zero
  simpa only [sub_zero, sub_sub_sub_cancel_right] using hh

theorem log_mul_nat_div_log_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.log (c * N) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hh := (log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log c)).add_const 1
  simp only [mul_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [Real.log_mul hc.ne' (by linarith : (N : ℝ) ≠ 0), add_div,
    div_self (Real.log_pos hNr).ne']
  simp only [div_eq_mul_inv, Pi.inv_apply]

theorem loglog_mul_nat_sub_loglog_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.log (Real.log (c * N)) - Real.log (Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hcN : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlog := Real.tendsto_log_atTop.comp hcN
  have hh := log_sub_log_tendsto_of_div (by norm_num : (0 : ℝ) < 1)
    (log_mul_nat_div_log_tendsto_one hc) (hlog.eventually_gt_atTop 0)
    (log_nat_tendsto_atTop.eventually_gt_atTop 0)
  simpa only [Real.log_one] using hh

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_LogCutoffScale

section SieveSource_SmallPrimeHarmonic

/-!
# Elementary small-prime harmonic bounds and the actual tame cutoff

The bound is obtained by a finite logarithmic telescope over all integers;
no Mertens theorem is used.  It proves the small-profile Markov loss tends
to zero at the actual quarter-power natural-number cutoff.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

theorem inv_succ_le_log_gap {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div hx.ne' hx1.ne'] at hh
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [he] at hh
  linarith

theorem sum_range_inv_succ_log (N : ℕ) :
    (∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [sum_range_succ]
      have hh := inv_succ_le_log_gap (x := (N : ℝ) + 1) (by positivity)
      norm_num only [Nat.cast_add, Nat.cast_one] at *
      linarith

theorem sum_range_inv_succ_le_log (N : ℕ) :
    (∑ k ∈ range N, 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log (N : ℝ) := by
  cases N with
  | zero => norm_num
  | succ N => simpa only [Nat.cast_add, Nat.cast_one] using sum_range_inv_succ_log N

theorem smallPrime_reciprocal_le_log (T : ℕ) :
    (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) ≤ 1 + Real.log (T : ℝ) := by
  have hh := sum_shifted_subset_le_range (smallPrimeWindow T) T
    (fun k => 1 / ((k : ℝ) + 1))
    (fun p hp => ⟨(mem_smallPrimeWindow.mp hp).1.two_le, (mem_smallPrimeWindow.mp hp).2⟩)
    (fun _ => by positivity)
  have he : (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) =
      ∑ p ∈ smallPrimeWindow T, 1 / (((p - 2 : ℕ) : ℝ) + 1) := by
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (mem_smallPrimeWindow.mp hp).1.two_le]
    norm_num
    ring
  rw [he]
  exact hh.trans (sum_range_inv_succ_le_log T)

theorem cubicSmallPrime_reciprocal_le {N : ℕ} (hN : 1 ≤ farTailLogScale N) :
    (∑ p ∈ smallPrimeWindow (cubicSmallCutoff N), 1 / ((p : ℝ) - 1)) ≤
      1 + Real.log 2 + 3 * Real.log (farTailLogScale N) := by
  have hx : 0 < farTailLogScale N := by linarith
  have hT : (0 : ℝ) < cubicSmallCutoff N :=
    lt_of_lt_of_le (pow_pos hx 3) (Nat.le_ceil _)
  have hb := (cubic_cutoff_scale_bounds hN).1
  have hh := Real.log_le_log hT hb
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 3 hx.ne'), Real.log_pow] at hh
  have hs := smallPrime_reciprocal_le_log (cubicSmallCutoff N)
  norm_num only [Nat.cast_ofNat] at hh
  linarith

theorem cubicSmallPrime_reciprocal_div_quarter_tendsto_zero :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ smallPrimeWindow (cubicSmallCutoff N), 1 / ((p : ℝ) - 1)) /
        (farTailLogScale N) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    farTailLogScale_tendsto_atTop
  have hc := hp.inv_tendsto_atTop.const_mul (1 + Real.log 2)
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
    farTailLogScale_tendsto_atTop).const_mul 3
  have hh := hc.add hl
  simp only [mul_zero, add_zero] at hh
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg
    (sum_nonneg fun p hp => div_nonneg (by norm_num) (by
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
      linarith)) (Real.rpow_nonneg (farTailLogScale_nonneg N) _))) _ hh
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  have hs := div_le_div_of_nonneg_right (cubicSmallPrime_reciprocal_le hN)
    (Real.rpow_nonneg (farTailLogScale_nonneg N) (1 / 4 : ℝ))
  simpa only [Pi.inv_apply, Function.comp_apply, add_div, div_eq_mul_inv, add_mul, mul_assoc] using hs

theorem quarterHeightCap_scale_tendsto_atTop :
    Tendsto (fun N : ℕ => quarterHeightCap (farTailLogScale N)) atTop atTop := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    farTailLogScale_tendsto_atTop
  apply tendsto_atTop.2
  intro K
  filter_upwards [hp.eventually_ge_atTop (K : ℝ)] with N hN
  exact Nat.le_floor hN

theorem cubicSmallPrime_reciprocal_div_tameCut_tendsto_zero :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ smallPrimeWindow (cubicSmallCutoff N), 1 / ((p : ℝ) - 1)) /
        (quarterHeightCap (farTailLogScale N) : ℝ)) atTop (𝓝 0) := by
  have hh := cubicSmallPrime_reciprocal_div_quarter_tendsto_zero.const_mul 2
  simp only [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg
    (sum_nonneg fun p hp => div_nonneg (by norm_num) (by
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
      linarith)) (Nat.cast_nonneg _))) _ hh
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    farTailLogScale_tendsto_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with N hN
  simp only [Function.comp_apply] at hN
  have hfloor := (Nat.lt_floor_add_one ((farTailLogScale N) ^ (1 / 4 : ℝ))).le
  have hhalf : (farTailLogScale N) ^ (1 / 4 : ℝ) / 2 ≤
      (quarterHeightCap (farTailLogScale N) : ℝ) := by
    unfold quarterHeightCap
    linarith
  have hsum : 0 ≤ ∑ p ∈ smallPrimeWindow (cubicSmallCutoff N), 1 / ((p : ℝ) - 1) :=
    sum_nonneg fun p hp => div_nonneg (by norm_num) (by
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
      linarith)
  have hs := div_le_div_of_nonneg_left hsum (by linarith :
    0 < (farTailLogScale N) ^ (1 / 4 : ℝ) / 2) hhalf
  exact hs.trans_eq (by ring)

theorem b_small_profile_threshold_eventually :
    ∀ᶠ N : ℕ in atTop, (2010000 : ℝ) *
      (∑ p ∈ smallPrimeWindow (cubicSmallCutoff N), 1 / ((p : ℝ) - 1)) ≤
        (quarterHeightCap (farTailLogScale N) : ℝ) := by
  have hh := cubicSmallPrime_reciprocal_div_tameCut_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2010000))
  filter_upwards [hh, quarterHeightCap_scale_tendsto_atTop.eventually_ge_atTop 1] with N hN hcap
  have hpos : (0 : ℝ) < quarterHeightCap (farTailLogScale N) := by exact_mod_cast (by omega :
    0 < quarterHeightCap (farTailLogScale N))
  have hs := (div_lt_iff₀ hpos).mp hN
  linarith

end
end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SmallPrimeHarmonic

section SieveSource_MertensWindowLimits

/-!
# Unconditional Mertens-II limits for the prime windows

The estimates use the Mertens prime-sum theorem.
This module proves the cutoff adapters, including all floors and the actual
positive logarithmic scale. No prime-sum asymptotic is assumed here.
-/

open Finset Filter PrimeGapNormality.Prime
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def mertensConstant : ℝ :=
  Classical.choose exists_tendsto_mertensPrimeReciprocalSum_sub_log_log

theorem mertens_prefix_error_tendsto :
    Tendsto (fun N : ℕ => mertensPrimeReciprocalSum N - Real.log (Real.log N))
      atTop (𝓝 mertensConstant) :=
  Classical.choose_spec exists_tendsto_mertensPrimeReciprocalSum_sub_log_log

theorem smallPrimeWindow_eq_primesLE (T : ℕ) : smallPrimeWindow T = T.primesLE := by
  ext p
  simp only [mem_smallPrimeWindow, Nat.mem_primesLE, and_comm]

theorem primeReciprocalSum_eq_prefix_sub {T z : ℕ} (hTz : T ≤ z) :
    primeReciprocalSum T z = mertensPrimeReciprocalSum z - mertensPrimeReciprocalSum T := by
  have h := sum_Ioc_consecutive (fun p : ℕ => if Nat.Prime p then (p : ℝ)⁻¹ else 0)
    (Nat.zero_le T) hTz
  unfold primeReciprocalSum middleWindow mertensPrimeReciprocalSum
  rw [Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero]
  simp only [sum_filter, one_div]
  linarith

theorem mertens_power_prefix_sub_scale_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => mertensPrimeReciprocalSum ⌊(N : ℝ) ^ a⌋₊ - farTailLogScale N)
      atTop (𝓝 (mertensConstant + Real.log a)) := by
  have hfloor : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ a⌋₊) atTop atTop := by
    have hh := primeWindowCutoff_tendsto_atTop (one_div_pos.mpr ha)
    change Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ (1 / (1 / a))⌋₊) atTop atTop at hh
    simpa only [one_div_one_div] using hh
  have hm := mertens_prefix_error_tendsto.comp hfloor
  have hl := loglog_floor_rpow_sub_scale_tendsto ha
  simpa only [Function.comp_apply, sub_add_sub_cancel] using hm.add hl

theorem mertens_small_prefix_le (T : ℕ) :
    mertensPrimeReciprocalSum T ≤ ∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1) := by
  unfold mertensPrimeReciprocalSum
  rw [← smallPrimeWindow_eq_primesLE]
  apply sum_le_sum
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
  rw [← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem mertens_small_prefix_nonneg (T : ℕ) : 0 ≤ mertensPrimeReciprocalSum T := by
  unfold mertensPrimeReciprocalSum
  positivity

theorem mertens_cubic_small_div_scale_tendsto_zero :
    Tendsto (fun N => mertensPrimeReciprocalSum (cubicSmallCutoff N) / farTailLogScale N)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (mertens_small_prefix_nonneg _) (farTailLogScale_nonneg N))) _
    cubicSmallPrime_reciprocal_div_quarter_tendsto_zero
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  have hquarter : (farTailLogScale N) ^ (1 / 4 : ℝ) ≤ farTailLogScale N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (mertensPrimeReciprocalSum (cubicSmallCutoff N)) / (farTailLogScale N) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (mertens_small_prefix_nonneg _)
        (Real.rpow_pos_of_pos (by linarith) _) hquarter
    _ ≤ _ := div_le_div_of_nonneg_right (mertens_small_prefix_le _) (Real.rpow_nonneg (farTailLogScale_nonneg N) _)

theorem div_scale_tendsto_one_of_sub_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N => f N - farTailLogScale N) atTop (𝓝 a)) :
    Tendsto (fun N => f N / farTailLogScale N) atTop (𝓝 1) := by
  have hh := (h.mul farTailLogScale_tendsto_atTop.inv_tendsto_atTop).add_const 1
  simp only [mul_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  change (f N - farTailLogScale N) * (farTailLogScale N)⁻¹ + 1 = f N / farTailLogScale N
  have hn : farTailLogScale N ≠ 0 := by linarith
  field_simp
  ring

theorem primeReciprocalSum_cubic_window_div_scale_tendsto_one {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N => primeReciprocalSum (cubicSmallCutoff N) (primeWindowCutoff u N) / farTailLogScale N)
      atTop (𝓝 1) := by
  have hz := div_scale_tendsto_one_of_sub_tendsto (mertens_power_prefix_sub_scale_tendsto (one_div_pos.mpr hu))
  have hh := hz.sub mertens_cubic_small_div_scale_tendsto_zero
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [cubicSmallCutoff_le_primeWindowCutoff_eventually hu] with N hN
  rw [primeReciprocalSum_eq_prefix_sub hN, sub_div]
  rfl

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_MertensWindowLimits

section SieveSource_SieveRemainderScale

/-! # The actual CRT remainder has the classical N^sigma log-polynomial size -/

open Finset Filter PrimeGapNormality.Prime
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem primeReciprocalSum_le_prefix (T z : ℕ) :
    (∑ p ∈ middleWindow T z, (p : ℝ)⁻¹) ≤ mertensPrimeReciprocalSum z := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _p _hp _hnot => by positivity)
  intro p hp
  have hh := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hh.1).2, hh.2⟩

theorem exists_uniform_sieve_log_remainder {u : ℝ} (hu : 0 < u) (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N in atTop, ∀ r ≤ R,
      Real.exp ((r : ℝ) * ∑ p ∈ middleWindow (cubicSmallCutoff N)
        (primeWindowCutoff u N), (p : ℝ)⁻¹) ≤ K * (sieveLogFactor N)^r := by
  let C := mertensConstant + Real.log (1 / u) + 1
  let K₀ := max 1 (3 * Real.exp C)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  refine ⟨K₀^R, one_le_pow₀ hK₀, ?_⟩
  have hpre := (mertens_power_prefix_sub_scale_tendsto (one_div_pos.mpr hu)).eventually
    (gt_mem_nhds (show mertensConstant + Real.log (1 / u) < C by dsimp [C]; linarith))
  filter_upwards [hpre, eventually_ge_atTop 1] with N hpreN hN r hr
  have hsum : (∑ p ∈ middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N),
      (p : ℝ)⁻¹) ≤ farTailLogScale N + C := by
    have hp := primeReciprocalSum_le_prefix (cubicSmallCutoff N) (primeWindowCutoff u N)
    change mertensPrimeReciprocalSum (primeWindowCutoff u N) - farTailLogScale N < C at hpreN
    linarith
  have hbase : Real.exp (∑ p ∈ middleWindow (cubicSmallCutoff N)
      (primeWindowCutoff u N), (p : ℝ)⁻¹) ≤ K₀ * sieveLogFactor N := by
    calc
      _ ≤ Real.exp (farTailLogScale N + C) := Real.exp_le_exp.mpr hsum
      _ = Real.exp C * Real.exp (farTailLogScale N) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp C * (3 * sieveLogFactor N) := by
        gcongr
        have he := exp_farTailLogScale_le (N := N) (by omega)
        unfold sieveLogFactor
        have hlog := Real.log_natCast_nonneg N
        have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      _ ≤ K₀ * sieveLogFactor N := by
        rw [← mul_assoc, mul_comm (Real.exp C) 3]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans (by norm_num) (sieveLogFactor_one_le N))
  calc
    _ = (Real.exp (∑ p ∈ middleWindow (cubicSmallCutoff N)
        (primeWindowCutoff u N), (p : ℝ)⁻¹))^r := by rw [Real.exp_nat_mul]
    _ ≤ (K₀ * sieveLogFactor N)^r := pow_le_pow_left₀ (by positivity) hbase r
    _ = K₀^r * (sieveLogFactor N)^r := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₀ hr)
      (pow_nonneg (le_trans (by norm_num) (sieveLogFactor_one_le N)) r)

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SieveRemainderScale

section SieveSource_SieveWeightsAsymptotic

/-! # Uniform passage from finite fundamental weights to actual sieve counts -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem cubicSmallCutoff_eventually_ge (K : ℕ) :
    ∀ᶠ N in atTop, K ≤ cubicSmallCutoff N := by
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop (max 1 (K : ℝ))] with N hN
  have h1 : 1 ≤ farTailLogScale N := (le_max_left _ _).trans hN
  have hK : (K : ℝ) ≤ farTailLogScale N := (le_max_right _ _).trans hN
  have hc : farTailLogScale N ≤ (farTailLogScale N)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  exact_mod_cast hK.trans (hc.trans (Nat.le_ceil _))

theorem exists_uniform_sieve_euler_relative (u σ : ℝ) (R : ℕ) (cap : ℕ → ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ᶠ N in atTop, (cap N : ℝ) ≤ C * farTailLogScale N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ r ≤ R,
      aFundamentalError u σ r + (aFundamentalError u σ r + 1) *
        (Real.exp (sieveUniformEulerError (cubicSmallCutoff N) R (cap N)) - 1) ≤
          aSieveRelative N u σ K r := by
  let E := 2 * (R : ℝ)^2 * (1 + C)
  let K := 2 * (aFundamentalError u σ R + 1) * E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [aFundamentalError_pos u σ R])) hE
  refine ⟨K, hK, ?_⟩
  filter_upwards [hcap, farTailLogScale_tendsto_atTop.eventually_ge_atTop (max 1 E)]
    with N hc hN r hr
  have h1 : 1 ≤ farTailLogScale N := (le_max_left _ _).trans hN
  have hEN : E ≤ farTailLogScale N := (le_max_right _ _).trans hN
  have hbound := cubic_euler_log_error_le (R := R) h1 hC
    (show (farTailLogScale N)^3 ≤ (cubicSmallCutoff N : ℝ) from Nat.le_ceil _) hc
    (le_refl (sieveUniformEulerError (cubicSmallCutoff N) R (cap N)))
  have hmono : aFundamentalError u σ r ≤ aFundamentalError u σ R := by
    unfold aFundamentalError
    gcongr
  have hh := euler_relative_error_le_inverse_scale h1 hE hEN
    (sieveUniformEulerError_nonneg (cubicSmallCutoff N) R (cap N))
    hbound (aFundamentalError_pos u σ r).le hmono
  exact add_le_add le_rfl hh

theorem fixedTupleSieve_mono_errors {N Q cap R : ℕ} {J P : Finset ℕ} {cut : ℝ}
    {ε₀ ε₁ A₀ A₁ : ℕ → ℝ}
    (H : FixedTupleSieve N Q J P cap R cut ε₀ A₀)
    (hP : ∀ p ∈ P, 1 ≤ p) (hε : ∀ r ≤ R, ε₀ r ≤ ε₁ r)
    (hA : ∀ r ≤ R, A₀ r ≤ A₁ r) :
    FixedTupleSieve N Q J P cap R cut ε₁ A₁ := by
  intro a ha r hr u hu d hd hg
  exact (H a ha r hr u hu d hd hg).trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hε r hr) (by positivity))
      (prod_nonneg fun j _hj => coreWeight_nonneg hP)) (hA r hr))

theorem FundamentalPrimeWeightScheme.fixedTupleSieve_eventually
    (H : FundamentalPrimeWeightScheme) {u σ : ℝ} (R : ℕ)
    (hu : 0 < u) (hσ : 0 < σ) (hlevel : 9 * (R : ℝ) + 1 ≤ u * σ)
    (J cap : ℕ → ℕ) (cut : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ᶠ N in atTop, J N ≤ cubicSmallCutoff N)
    (hcap : ∀ᶠ N in atTop, (cap N : ℝ) ≤ C * farTailLogScale N) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N in atTop,
      FixedTupleSieve N (cubicPrimeModulus N) (Ioc 0 (J N))
        (middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N)) (cap N) R (cut N)
        (aSieveRelative N u σ K) (sieveAbsolute N K σ) := by
  obtain ⟨Ke, hKe, he⟩ := exists_uniform_sieve_euler_relative u σ R cap hC hcap
  obtain ⟨Ka, hKa, ha⟩ := exists_uniform_sieve_log_remainder hu R
  let K := max Ka Ke
  have hKaK : Ka ≤ K := le_max_left _ _
  have hKeK : Ke ≤ K := le_max_right _ _
  refine ⟨K, hKa.trans hKaK, ?_⟩
  filter_upwards [H u σ R hu hσ hlevel, hJ, he, ha,
    cubicSmallCutoff_eventually_ge 1, cubicSmallCutoff_eventually_ge (2 * R),
    eventually_ge_atTop 1] with N hw hj hrel habs hT hlarge hN
  have hcop : ∀ p ∈ middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N),
      Nat.Coprime (cubicPrimeModulus N) p := by
    intro p hp
    have hh := mem_filter.mp hp
    exact smallHeightModulus_coprime_prime hh.2 (mem_Ioc.mp hh.1).1
  have hZ : (1 : ℝ) ≤ (N : ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hN) hσ.le
  have hf := fixedTupleSieve_of_fundamental_weights (N := N) (cap := cap N) (cut := cut N)
    (aFundamentalError u σ) (cubicPrimeModulus_pos N) (by omega) hj hlarge hcop
    (fun r _hr => (aFundamentalError_pos u σ r).le) hZ hw
  apply fixedTupleSieve_mono_errors hf
    (fun p hp => (mem_filter.mp hp).2.one_lt.le)
  · intro r hr
    apply (hrel r hr).trans
    unfold aSieveRelative
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hKeK (farTailLogScale_nonneg N))
  · intro r hr
    calc
      _ ≤ (N : ℝ)^σ * (Ka * sieveLogFactor N^r) :=
        mul_le_mul_of_nonneg_left (habs r hr) (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
      _ ≤ sieveAbsolute N K σ r := by
        unfold sieveAbsolute
        have h := mul_le_mul_of_nonneg_right hKaK
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
            (pow_nonneg (le_trans (by norm_num) (sieveLogFactor_one_le N)) r))
        nlinarith

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_SieveWeightsAsymptotic

section SieveSource_AEB4Inputs

/-!
# The four primitive analytic inputs used for the EB4 conclusion

These are literal fixed-tuple counts, Bernoulli point atoms and two prime
sums.  None is a factorial moment, a block frequency, an event budget or
a conclusion about the real series.  The classical fundamental-lemma and
Mertens/LCLT proofs remain explicit hypotheses at this formal boundary.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

structure RawAnalyticInputs (K C : ℝ) : Prop where
  error_nonneg : 0 ≤ K
  atom_constant_nonneg : 0 ≤ C
  sieve : ∀ᶠ N in atTop,
    FixedTupleSieve N (cubicPrimeModulus N) (Ioc 0 (shiftWindow N))
      (middleWindow (cubicSmallCutoff N) (middleCutoff N)) (2 * shiftWindow N) 3072
      (productCutoff N) (aSieveRelative N 1769472 (1 / 2) K) (sieveAbsolute N K (1 / 2))
  atoms : ∀ᶠ N in atTop, ∀ s : ℕ,
    bernoulliAtom (middleWindow (cubicSmallCutoff N) (middleCutoff N)) s ≤
      C / Real.sqrt (farTailLogScale N)
  far_prime_sum : ∀ᶠ N in atTop,
    primeReciprocalSum (middleCutoff N) (3 * N) ≤ Real.log 1769472 + 1
  tilted_prime_sum : ∀ᶠ N in atTop,
    (∑ p ∈ middleWindow (cubicSmallCutoff N) (middleCutoff N),
      ((p : ℝ) ^ (rankinTilt N - 1) - (p : ℝ)⁻¹)) ≤ 192 * (11 / 10)

theorem rankinTilt_nonneg_eventually : ∀ᶠ N in atTop, 0 ≤ rankinTilt N := by
  have hz := (primeWindowCutoff_tendsto_atTop (by norm_num : (0 : ℝ) < 1769472)).eventually_ge_atTop 2
  filter_upwards [hz] with N hN
  unfold rankinTilt
  exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg _)

theorem rankin_exponent_eventually {K C : ℝ} (H : RawAnalyticInputs K C) :
    ∀ᶠ N in atTop,
      primeRankinExponent (cubicSmallCutoff N) (middleCutoff N) (rankinTilt N)
        (productCutoff N) ≤ -192 * (Real.log 192 - 11 / 10) := by
  have hz := (primeWindowCutoff_tendsto_atTop (by norm_num : (0 : ℝ) < 1769472)).eventually_ge_atTop 2
  filter_upwards [H.tilted_prime_sum, hz, eventually_ge_atTop 2] with N hp hz hN
  have hz' : 1 < (middleCutoff N : ℝ) := by
    have h : (2 : ℝ) ≤ middleCutoff N := by exact_mod_cast hz
    linarith
  have hn' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hh := primeRankinExponent_le_of_tilted_sum (cubicSmallCutoff N) (middleCutoff N)
    hn' hz' (by norm_num : (0 : ℝ) < 1769472) (by norm_num : (1 : ℝ) ≤ 192)
    (primeWindowCutoff_le 1769472 N) hp
  convert! hh using 1
  norm_num only [productCutoff, coreProductCutoff, rankinTilt, div_self]

theorem raw_patterns_eventually {K C : ℝ} (H : RawAnalyticInputs K C) :
    ∀ᶠ N in atTop, ∀ hN : 2 * cubicPrimeModulus N ≤ N,
      ∀ hJT : shiftWindow N ≤ cubicSmallCutoff N,
      ∀ a ∈ range (cubicPrimeModulus N), ∀ s ≤ 3072,
      (aAPData N (cubicPrimeModulus N) a (cubicPrimeModulus_pos N) hN
        (shiftWindow N) (cubicSmallCutoff N) (middleCutoff N) (2 * shiftWindow N)
        (productCutoff N) hJT).RawExactPatternEstimate
          s relativeSieveAllowance (sieveNormalizedRemainder N K (1 / 2) 3072) := by
  have hlim := aNormalizedRelative_eventually_le_twice 1769472 (1 / 2) K 3072
  filter_upwards [H.sieve, hlim] with N hs hl
  intro hN hJT a ha s hs'
  have h := fixedTupleSieve_to_a_normalized hs hN hJT H.error_nonneg a ha s hs'
  apply ArithmeticSieveData.rawExactPatternEstimate_mono _ h _ le_rfl
  convert! hl using 1
  norm_num [aFundamentalError, relativeSieveAllowance]
  ring

end LambertDigits.Digits.Foundation.Resonant.EB4

end SieveSource_AEB4Inputs

section SieveSource_AEB4Residual

/-! # All nonconstant terms in the actual EB4 lower bound vanish -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

noncomputable def vanishingError (K C : ℝ) (N : ℕ) : ℝ :=
  actualResidual (shiftWindow N) (cubicSmallCutoff N) (middleCutoff N)
    (quarterHeightCap (farTailLogScale N)) (productCutoff N)
    (C / Real.sqrt (farTailLogScale N)) (sieveNormalizedRemainder N K (1 / 2) 3072) +
  (cubicPrimeModulus N : ℝ) / N +
  aRegularityError N (shiftWindow N) (cubicSmallCutoff N) (fun _ => linearSmallCap N) +
  aFarBadMass (fun v => v + 1) 2 2 512 N (shiftWindow N)

theorem actualResidual_tendsto_zero {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    Tendsto (fun N => actualResidual (shiftWindow N) (cubicSmallCutoff N) (middleCutoff N)
      (quarterHeightCap (farTailLogScale N)) (productCutoff N)
      (C / Real.sqrt (farTailLogScale N)) (sieveNormalizedRemainder N K (1 / 2) 3072))
      atTop (𝓝 0) := by
  have hcollision := cubic_prime_square_error_tendsto_zero farTailLogScale
    farTailLogScale_tendsto_atTop shiftWindow cubicSmallCutoff middleCutoff
    (by norm_num : (0 : ℝ) ≤ 102) shiftWindow_linear
    (Eventually.of_forall (fun N => Nat.le_ceil ((farTailLogScale N) ^ 3)))
  have hatom := quarter_height_atom_loss_tendsto_zero farTailLogScale
    (fun N => C / Real.sqrt (farTailLogScale N)) farTailLogScale_tendsto_atTop hC
    (Eventually.of_forall (fun N => div_nonneg hC (Real.sqrt_nonneg _)))
    (Eventually.of_forall (fun N => le_rfl)) 1388 0 0
  have hpat (s : ℕ) (hs : s ≤ max (2 * 1536) 2048) :
      Tendsto (fun N => ((shiftWindow N : ℝ) * (⌊productCutoff N⌋₊ : ℕ)) ^ s *
        sieveNormalizedRemainder N K (1 / 2) 3072) atTop (𝓝 0) := by
    have hs' : (s : ℝ) ≤ 3072 := by exact_mod_cast hs
    apply a_pattern_remainder_tendsto_zero shiftWindow (by norm_num : (0 : ℝ) ≤ 102) hK s 3072
      (show (1 / 2 : ℝ) + s * (1 / 9216) < 1 by nlinarith) shiftWindow_linear
  apply aResidualError_tendsto_zero
  · simpa only [one_div, inv_pow] using hcollision
  · simpa only [Nat.zero_mul, Nat.add_zero] using hatom
  · exact hpat

theorem vanishingError_tendsto_zero {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    Tendsto (vanishingError K C) atTop (𝓝 0) := by
  have hQ : Tendsto (fun N => (cubicPrimeModulus N : ℝ) / N) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using cubicPrimeModulus_div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1)
  have hreg := aRegularityError_cubic_tendsto_zero shiftWindow (by norm_num : (0 : ℝ) ≤ 102)
    shiftWindow_linear
  have h := (((actualResidual_tendsto_zero hK hC).add hQ).add hreg).add far_bad_tendsto_zero
  convert! h using 1
  simp only [add_zero]

end LambertDigits.Digits.Foundation.Resonant.EB4

end SieveSource_AEB4Residual

section SieveSource_AEB4Theorem

/-!
# EB(4) is not normal: the complete deduction from the four raw analytic inputs

Every finite probability, arithmetic exception, buffer, summability,
residue-class averaging and limiting step is proved by the imported chain.
The remaining hypotheses are displayed in `EB4.RawAnalyticInputs`: actual
FI pattern counts, actual Bernoulli point atoms and actual prime sums.
This theorem does not assert that those classical hypotheses have already
been proved in Lean.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

theorem actual_zero_word_lower_eventually {K C : ℝ} (H : RawAnalyticInputs K C) :
    ∀ᶠ N in atTop, actualDensity - vanishingError K C N ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 4 512
        (seriesValue (profileProduct (fun v => v + 1)) 4) n = 0 then 1 else 0) := by
  have hh := quarter_height_bad_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 131072))
  filter_upwards [modulus_geometry_eventually, H.atoms, H.far_prime_sum,
    rankin_exponent_eventually H, raw_patterns_eventually H,
    rankinTilt_nonneg_eventually, hh] with N hgeo hatom hμ hR hraw hη hheight
  have hN : 0 < N := by have hQ := cubicPrimeModulus_pos N; omega
  have hc : 0 < productCutoff N := coreProductCutoff_pos (1 / 9216) hN
  have h := eb4_512_finite_bound (fun _ => linearSmallCap N) N (cubicPrimeModulus N)
    (shiftWindow N) (cubicSmallCutoff N) (middleCutoff N) (quarterHeightCap (farTailLogScale N))
    (productCutoff N) (rankinTilt N) (C / Real.sqrt (farTailLogScale N))
    (sieveNormalizedRemainder N K (1 / 2) 3072) (cubicPrimeModulus_pos N) hgeo.1
    hgeo.2.2.2 hgeo.2.1 hgeo.2.2.1 (cubicPrimeModulus_spec N) hη hc
    (div_nonneg H.atom_constant_nonneg (Real.sqrt_nonneg _))
    (sieveNormalizedRemainder_nonneg N H.error_nonneg (1 / 2) 3072)
    hheight.le hatom hμ hR (hraw hgeo.1 hgeo.2.1)
  unfold vanishingError
  linarith

theorem actual_zero_word_excess_eventually {K C : ℝ} (H : RawAnalyticInputs K C) :
    ∀ᶠ N in atTop, (2 : ℝ) / 4 ^ 512 ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 4 512
        (seriesValue (profileProduct (fun v => v + 1)) 4) n = 0 then 1 else 0) := by
  have hg : (2 : ℝ) / 4 ^ 512 < actualDensity := by
    exact lt_trans (div_lt_div_of_pos_right (by norm_num) (by positivity)) actualDensity_gt
  have hlim : Tendsto (fun N => actualDensity - vanishingError K C N) atTop (𝓝 actualDensity) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (vanishingError_tendsto_zero H.error_nonneg H.atom_constant_nonneg)
  filter_upwards [actual_zero_word_lower_eventually H, hlim.eventually (lt_mem_nhds hg)] with N hn hg'
  exact hg'.le.trans hn

theorem divisor_profile_not_normal_of_raw {K C : ℝ} (H : RawAnalyticInputs K C) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 4 (seriesValue (profileProduct (fun v => v + 1)) 4) := by
  apply not_normal_of_dyadic_zero_excess (L := 512) (by decide : 0 < 4)
    (δ := (2 : ℝ) / 4 ^ 512) (div_lt_div_of_pos_right (by norm_num) (by positivity))
  filter_upwards [actual_zero_word_excess_eventually H] with N hN
  convert! hN using 1
  simp only [dyadicMean, dyadicFrequency, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
  ext n
  simp only [mem_filter, wordAt_zero_iff (by decide : 0 < 4)]

theorem erdosBorwein_four_not_normal_of_raw {K C : ℝ} (H : RawAnalyticInputs K C) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 4 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4) := by
  rw [← positive_divisor_profile_eq_erdosBorwein (by decide : 2 ≤ 4),
    isNormal_positiveSeries_iff_seriesValue (summable_divisor_profile_terms (by decide : 2 ≤ 4))]
  exact divisor_profile_not_normal_of_raw H

end LambertDigits.Digits.Foundation.Resonant.EB4

end SieveSource_AEB4Theorem

section SieveSource_MertensTailWindows

/-! # Unconditional reciprocal-prime sums on the far and medium windows -/

open Finset Filter PrimeGapNormality.Prime
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem mertens_prefix_mul_sub_scale_tendsto {c : ℕ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => mertensPrimeReciprocalSum (c * N) - farTailLogScale N)
      atTop (𝓝 mertensConstant) := by
  have hmul : Tendsto (fun N : ℕ => c * N) atTop atTop := by
    apply Filter.tendsto_atTop_mono (f := id) _ tendsto_id
    intro N
    dsimp
    exact Nat.le_mul_of_pos_left N hc
  have hm := mertens_prefix_error_tendsto.comp hmul
  have hlog := (loglog_mul_nat_sub_loglog_tendsto_zero (show (0 : ℝ) < c by exact_mod_cast hc)).sub
    farTailLogScale_sub_loglog_tendsto_zero
  have hh := hm.add hlog
  convert! hh using 1
  · funext N
    simp only [Function.comp_apply, Nat.cast_mul]
    ring
  · simp

theorem primeReciprocalSum_far_tendsto {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (fun N => primeReciprocalSum (primeWindowCutoff u N) (3 * N))
      atTop (𝓝 (Real.log u)) := by
  have hu0 : 0 < u := by linarith
  have hbig := mertens_prefix_mul_sub_scale_tendsto (by decide : 0 < 3)
  have hsmall := mertens_power_prefix_sub_scale_tendsto (one_div_pos.mpr hu0)
  have hh := hbig.sub hsmall
  have hlim : mertensConstant - (mertensConstant + Real.log (1 / u)) = Real.log u := by
    rw [one_div, Real.log_inv]
    ring
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hz : primeWindowCutoff u N ≤ 3 * N :=
    (primeWindowCutoff_le_nat hu hN).trans (by omega)
  rw [primeReciprocalSum_eq_prefix_sub hz]
  change (mertensPrimeReciprocalSum (3 * N) - farTailLogScale N) -
    (mertensPrimeReciprocalSum (primeWindowCutoff u N) - farTailLogScale N) = _
  ring

theorem primeReciprocalSum_far_eventually_le {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, primeReciprocalSum (primeWindowCutoff u N) (3 * N) ≤ Real.log u + δ :=
  ((primeReciprocalSum_far_tendsto hu).eventually (gt_mem_nhds (by linarith))).mono (fun _ h => h.le)

theorem primeReciprocalSum_power_window_tendsto {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto (fun N : ℕ => primeReciprocalSum ⌊(N : ℝ) ^ α⌋₊ ⌊(N : ℝ) ^ β⌋₊)
      atTop (𝓝 (Real.log β - Real.log α)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hh := (mertens_power_prefix_sub_scale_tendsto hβ).sub
    (mertens_power_prefix_sub_scale_tendsto hα)
  have hlim : mertensConstant + Real.log β - (mertensConstant + Real.log α) =
      Real.log β - Real.log α := by ring
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcuts : ⌊(N : ℝ) ^ α⌋₊ ≤ ⌊(N : ℝ) ^ β⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn hαβ)
  rw [primeReciprocalSum_eq_prefix_sub hcuts]
  ring

theorem primeReciprocalSum_power_window_eventually_le {α β δ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      primeReciprocalSum ⌊(N : ℝ) ^ α⌋₊ ⌊(N : ℝ) ^ β⌋₊ ≤ Real.log β - Real.log α + δ :=
  ((primeReciprocalSum_power_window_tendsto hα hαβ).eventually
    (gt_mem_nhds (by linarith))).mono (fun _ h => h.le)

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_MertensTailWindows

section SieveSource_BernoulliPrimeAtoms

/-! # Unconditional atom bounds for the actual prime window

Mertens-II, the elementary prime-square tail, and the exact Bernoulli to
Poisson comparison prove the upper atom bound used in Theorem.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem bernoulliAtom_le_six_div_sqrt_of_prime_sum {T z : ℕ} (hT : 2 ≤ T)
    {lam : ℝ} (hlam : 4 ≤ lam) (hmean : lam / 2 ≤ primeReciprocalSum T z) (k : ℕ) :
    bernoulliAtom (middleWindow T z) k ≤ 6 / Real.sqrt lam := by
  let q : ℕ → ℝ := fun p => (p : ℝ)⁻¹
  have hq : ∀ p ∈ middleWindow T z, 0 ≤ q p ∧ q p ≤ 1 / 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    refine ⟨by dsimp [q]; positivity, ?_⟩
    dsimp [q]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hsq : (∑ p ∈ middleWindow T z, (q p)^2) ≤ 1 / 2 := by
    have hh := prime_square_tail_le (T := T) (z := z) (by omega)
    have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
    calc
      _ ≤ 1 / (T : ℝ) := by simpa only [q, one_div, inv_pow] using hh
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hTr
  have hmean' : lam / 2 ≤ bernoulliMean q (middleWindow T z) := by
    simpa only [bernoulliMean, primeReciprocalSum, q, one_div] using hmean
  have hh := bernoulliLawAtom_le_six_div_sqrt q (middleWindow T z) hq hsq hlam hmean' k
  exact hh

theorem bernoulli_prime_window_atoms_eventually {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      bernoulliAtom (middleWindow (cubicSmallCutoff N) (primeWindowCutoff u N)) k ≤
        6 / Real.sqrt (farTailLogScale N) := by
  have hm := (primeReciprocalSum_cubic_window_div_scale_tendsto_one hu).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hm, farTailLogScale_tendsto_atTop.eventually_ge_atTop 4] with N hmN hlam
  have hx0 : 0 < farTailLogScale N := by linarith
  have hmean : farTailLogScale N / 2 ≤
      primeReciprocalSum (cubicSmallCutoff N) (primeWindowCutoff u N) := by
    have hh := (lt_div_iff₀ hx0).mp hmN
    linarith
  have hT : 2 ≤ cubicSmallCutoff N := by
    have hceil : (farTailLogScale N)^3 ≤ (cubicSmallCutoff N : ℝ) := Nat.le_ceil _
    have hh : (2 : ℝ) ≤ cubicSmallCutoff N := by nlinarith [sq_nonneg (farTailLogScale N - 4)]
    exact_mod_cast hh
  exact fun k => bernoulliAtom_le_six_div_sqrt_of_prime_sum hT hlam hmean k

end LambertDigits.Digits.Foundation.Resonant

end SieveSource_BernoulliPrimeAtoms

section SieveSource_AEB4SieveOnly

/-! # The explicit EB(4), L = 512 endpoint from one literal sieve input -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

structure SieveInput (K : ℝ) : Prop where
  error_nonneg : 0 ≤ K
  sieve : ∀ᶠ N in atTop,
    FixedTupleSieve N (cubicPrimeModulus N) (Ioc 0 (shiftWindow N))
      (middleWindow (cubicSmallCutoff N) (middleCutoff N)) (2 * shiftWindow N) 3072
      (productCutoff N) (aSieveRelative N 1769472 (1 / 2) K) (sieveAbsolute N K (1 / 2))

theorem SieveInput.to_raw {K : ℝ} (H : SieveInput K) : RawAnalyticInputs K 6 := by
  refine {
    error_nonneg := H.error_nonneg
    atom_constant_nonneg := by norm_num
    sieve := H.sieve
    atoms := ?_
    far_prime_sum := ?_
    tilted_prime_sum := ?_ }
  · exact bernoulli_prime_window_atoms_eventually (by norm_num : (0 : ℝ) < 1769472)
  · exact primeReciprocalSum_far_eventually_le
      (by norm_num : (1 : ℝ) ≤ 1769472) (by norm_num : (0 : ℝ) < 1)
  · exact prime_tilt_sum_eventually_le cubicSmallCutoff (primeWindowCutoff 1769472)
      (primeWindowCutoff_tendsto_atTop (by norm_num : (0 : ℝ) < 1769472))
      (by norm_num : (1 : ℝ) ≤ 192) (by norm_num : (192 : ℝ) - 1 < 192 * (11 / 10))

theorem actual_zero_word_excess_of_sieve {K : ℝ} (H : SieveInput K) :
    ∀ᶠ N in atTop, (2 : ℝ) / 4 ^ 512 ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 4 512
        (seriesValue (profileProduct (fun v => v + 1)) 4) n = 0 then 1 else 0) :=
  actual_zero_word_excess_eventually H.to_raw

theorem erdosBorwein_four_not_normal_of_sieve {K : ℝ} (H : SieveInput K) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 4 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4) :=
  erdosBorwein_four_not_normal_of_raw H.to_raw

end LambertDigits.Digits.Foundation.Resonant.EB4

end SieveSource_AEB4SieveOnly

end LambertSieveCollection

section LambertSieveKernels

/-!
# The proved relative sieve on literal squarefree exact-core patterns

The `exactCore` convention excludes prime squares. Selected primes
therefore have local forbidden density `1/p`, while unselected primes have
`m/p`. The variable-density form proved in the variable-density sieve module treats both
conditions directly using the CRT counting theorem. No exact-core
count or sieve weight is assumed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Sieve.RelativeSieve LambertDigits.Arithmetic.Model.ModelBandExpansion

set_option backward.isDefEq.respectTransparency false

/-- Literal squarefree core counting with the relative Euler main term. -/
theorem exact_pattern_relative_euler (G : PrimePatternGeometry) (N : ℕ)
    (X z : ℝ) (hX : 1 ≤ X) (hlog : 2 ≤ Real.log X) (hz : 1 ≤ z)
    (k : ℕ) (hk : Even k) (hm : 1 ≤ G.shifts.card)
    (hkm : 2 * G.shifts.card ≤ k) (hε : sieveEpsilon G.shifts.card k ≤ 1)
    (hupper : z ≤ X ^ ((8 * (k : ℝ) + 16)⁻¹))
    (hP : ∀ p ∈ G.primes,
      max (2 * (G.shifts.card : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z) :
    |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) - G.sieveBaseMass N * G.sieveEulerProduct| ≤
      (sieveEpsilon G.shifts.card k / 2) * G.sieveBaseMass N * G.sieveEulerProduct +
        X ^ (1 / 4 : ℝ) * (Real.log X) ^ (G.shifts.card + 1) := by
  let I := (Ioc N (2 * N)).filter G.basePattern
  let q : ℕ → ℝ := fun p => (G.localMultiplicity p : ℝ) / p
  have hq (p : ℕ) (hp : p ∈ G.primes) :
      0 ≤ q p ∧ q p ≤ (G.shifts.card : ℝ) / p := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast G.localMultiplicity_le_card hm p)
      (Nat.cast_nonneg p)
  have hcnt (S : Finset ℕ) (hS : S ⊆ G.primes) :
      |(∑ n ∈ I, allHits S (G.badPrime n)) - G.sieveBaseMass N * ∏ p ∈ S, q p| ≤
        (G.shifts.card : ℝ) ^ S.card := by
    have hsum : (∑ n ∈ I, allHits S (G.badPrime n)) = (G.intersectionCount N S : ℝ) := by
      dsimp only [I]
      rw [sum_filter, G.intersectionCount_eq_sum]
      apply sum_congr rfl
      intro n hn
      have hsub : S ⊆ G.badPrimes n ↔ ∀ p ∈ S, G.badPrime n p := by
        constructor
        · intro h p hp
          exact (mem_filter.mp (h hp)).2
        · intro h p hp
          exact mem_filter.mpr ⟨hS hp, h p hp⟩
      simp only [allHits, hsub, ite_and]
    rw [hsum]
    have hc := G.intersectionCount_density_error N S hS
    have hprod : ((∏ p ∈ S, G.localMultiplicity p : ℕ) : ℝ) ≤
        (G.shifts.card : ℝ) ^ S.card := by
      rw [Nat.cast_prod]
      calc
        (∏ p ∈ S, (G.localMultiplicity p : ℝ)) ≤ ∏ _p ∈ S, (G.shifts.card : ℝ) := by
          apply prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
          intro p hp
          exact_mod_cast G.localMultiplicity_le_card hm p
        _ = _ := prod_const _
    exact hc.trans hprod
  have hh := sieve_window_variable_density X z hX hlog hz k hk G.shifts.card hm hkm hε
    hupper G.primes (fun p hp => ⟨G.prime p hp, hP p hp⟩) q hq I G.badPrime
      (G.sieveBaseMass N) (G.sieveBaseMass_nonneg N) hcnt
  have hset : I.filter (fun n => ∀ p ∈ G.primes, ¬ G.badPrime n p) =
      (Ioc N (2 * N)).filter G.exactPattern := by
    ext n
    have hempty : G.badPrimes n = ∅ ↔ ∀ p ∈ G.primes, ¬ G.badPrime n p := by
      simp only [PrimePatternGeometry.badPrimes, filter_eq_empty_iff]
    simp only [I, mem_filter, PrimePatternGeometry.exactPattern, hempty, and_assoc]
  rw [hset] at hh
  change |(G.siftedCount N : ℝ) - G.sieveBaseMass N * G.sieveEulerProduct| ≤ _ at hh
  rw [G.siftedCount_eq_exactPatternCount] at hh
  exact hh

/-- The independent atom mass remains a multiplicative factor in the error. -/
theorem exact_pattern_relative_core (G : PrimePatternGeometry) (N : ℕ)
    (X z : ℝ) (hX : 1 ≤ X) (hlog : 2 ≤ Real.log X) (hz : 1 ≤ z)
    (k : ℕ) (hk : Even k) (hm : 1 ≤ G.shifts.card)
    (hkm : 2 * G.shifts.card ≤ k) (hε : sieveEpsilon G.shifts.card k ≤ 1)
    (hupper : z ≤ X ^ ((8 * (k : ℝ) + 16)⁻¹))
    (hP : ∀ p ∈ G.primes,
      max (2 * (G.shifts.card : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (η : ℝ) (hη : sieveEpsilon G.shifts.card k / 2 ≤ η) :
    |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) -
      ((N : ℝ) / G.modulus) * ∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)| ≤
      ((N : ℝ) / G.modulus) * (η + (η + 1) * (Real.exp G.eulerLogError - 1)) *
        (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) +
      X ^ (1 / 4 : ℝ) * (Real.log X) ^ (G.shifts.card + 1) := by
  have hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p := by
    intro p hp
    have hh := (le_max_left _ _).trans_lt (hP p hp).1
    exact_mod_cast hh.le
  have hη0 : 0 ≤ η := (div_nonneg (sieve_epsilon_nonneg _ _) (by norm_num)).trans hη
  have hraw := exact_pattern_relative_euler G N X z hX hlog hz k hk hm hkm hε hupper hP
  have hX0 := G.sieveBaseMass_nonneg N
  have hV0 := (G.sieveEulerProduct_pos hm hlarge).le
  have hc : |(exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) : ℝ) - G.sieveBaseMass N * G.sieveEulerProduct| ≤
      G.sieveBaseMass N * η * G.sieveEulerProduct +
        X ^ (1 / 4 : ℝ) * (Real.log X) ^ (G.shifts.card + 1) := by
    apply hraw.trans
    refine add_le_add ?_ le_rfl
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hX0) hV0
    nlinarith
  have he := G.sieveEulerProduct_relative_error hm hlarge
  have htri := abs_sub_le
    (exactPatternCount N G.modulus G.residue G.primes G.shifts (fun j => G.assignedCore j) : ℝ)
    (G.sieveBaseMass N * G.sieveEulerProduct) (G.sieveBaseMass N * G.independentEulerProduct)
  have hmul : |G.sieveBaseMass N * G.sieveEulerProduct -
      G.sieveBaseMass N * G.independentEulerProduct| ≤
        G.sieveBaseMass N * ((Real.exp G.eulerLogError - 1) * G.independentEulerProduct) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hX0]
    exact mul_le_mul_of_nonneg_left he hX0
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp he).2 (mul_nonneg hX0 hη0)
  rw [G.sieveBaseMass_mul_independentEuler N] at htri hmul
  have heq : ((N : ℝ) / G.modulus) * (η + (η + 1) * (Real.exp G.eulerLogError - 1)) *
      (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) =
      G.sieveBaseMass N * (η + (η + 1) * (Real.exp G.eulerLogError - 1)) *
        G.independentEulerProduct := by
    rw [show G.sieveBaseMass N * (η + (η + 1) * (Real.exp G.eulerLogError - 1)) *
      G.independentEulerProduct = (η + (η + 1) * (Real.exp G.eulerLogError - 1)) *
      (G.sieveBaseMass N * G.independentEulerProduct) by ring,
      G.sieveBaseMass_mul_independentEuler N]
    ring
  rw [heq]
  nlinarith

/-- Uniform finite-tuple estimate. Every progression and square condition is literal. -/
theorem fixed_tuple_sieve_of_relative_hooley
    {N Q J T z cap R k : ℕ} {cut X : ℝ} (η : ℕ → ℝ)
    (hQ : 0 < Q) (hT : 0 < T) (hJT : J ≤ T)
    (hX : 1 ≤ X) (hlog : 2 ≤ Real.log X) (hz : 1 ≤ (z : ℝ))
    (hk : Even k) (hkm : 2 * R ≤ k)
    (hε : ∀ r, 1 ≤ r → r ≤ R → sieveEpsilon r k ≤ 1)
    (hη : ∀ r, 1 ≤ r → r ≤ R → sieveEpsilon r k / 2 ≤ η r)
    (hη0 : ∀ r ≤ R, 0 ≤ η r)
    (hupper : (z : ℝ) ≤ X ^ ((8 * (k : ℝ) + 16)⁻¹))
    (hprimeLower : max (2 * (R : ℝ)) sieveThreshold ≤ (T : ℝ))
    (hcop : ∀ p ∈ middleWindow T z, Nat.Coprime Q p) :
    FixedTupleSieve N Q (Ioc 0 J) (middleWindow T z) cap R cut
      (fun r => η r + (η r + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1))
      (fun r => X ^ (1 / 4 : ℝ) * (Real.log X) ^ (r + 1)) := by
  intro a _ha r hr u hu d hd hg
  obtain ⟨huJ, hur⟩ := mem_powersetCard.mp hu
  have hP : ∀ p ∈ middleWindow T z, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have hsub : ∀ j : u, d j ⊆ middleWindow T z := fun j => (hd j).1
  have hsmall : ∀ j ∈ u, ∀ p ∈ middleWindow T z, j < p := by
    intro j hj p hp
    have hjJ := (mem_Ioc.mp (huJ hj)).2
    have hpT := (mem_Ioc.mp (mem_filter.mp hp).1).1
    omega
  have hnonneg : 0 ≤ η r + (η r + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1) := by
    have he := Real.one_le_exp_iff.mpr (sieveUniformEulerError_nonneg T R cap)
    have hηr := hη0 r hr
    positivity
  by_cases hr0 : r = 0
  · have hu0 : u = ∅ := card_eq_zero.mp (hur.trans hr0)
    subst u
    have hc : exactPatternCount N Q a (middleWindow T z) ∅ d = (apClass N Q a).card := by
      simp [exactPatternCount]
    have hm : (∏ j : (∅ : Finset ℕ), coreWeight (middleWindow T z) (d j)) = 1 := by simp
    rw [hc, hm, hr0]
    simp only [mul_one, zero_add, pow_one]
    have hcard := (apClass_card_error (N := N) (a := a) hQ).le
    have hmain : 0 ≤ (N : ℝ) / Q *
        (η 0 + (η 0 + 1) * (Real.exp (sieveUniformEulerError T R cap) - 1)) :=
      mul_nonneg (by positivity) (by simpa only [hr0] using hnonneg)
    have hpow : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have habs : 1 ≤ X ^ (1 / 4 : ℝ) * Real.log X := by
      have hh := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ Real.log X)
      nlinarith
    linarith
  · have hr1 : 1 ≤ r := by omega
    let G := primePatternOfTuple Q a u (middleWindow T z) d hQ hP hsub hsmall hcop
    have hGshifts : G.shifts = u := rfl
    have hGcard : G.shifts.card = r := by rw [hGshifts, hur]
    have hPG : ∀ p ∈ G.primes,
        max (2 * (G.shifts.card : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ (z : ℝ) := by
      intro p hp
      obtain ⟨hpwin, _⟩ := mem_filter.mp hp
      obtain ⟨hTp, hpz⟩ := mem_Ioc.mp hpwin
      have hGrR : (G.shifts.card : ℝ) ≤ R := by
        rw [hGcard]
        exact_mod_cast hr
      refine ⟨?_, by exact_mod_cast hpz⟩
      apply lt_of_le_of_lt _ (by exact_mod_cast hTp : (T : ℝ) < p)
      apply le_trans _ hprimeLower
      exact max_le_max (by linarith) le_rfl
    have hc := exact_pattern_relative_core G N X z hX hlog hz k hk
      (by rw [hGcard]; exact hr1) (by rw [hGcard]; omega)
      (by rw [hGcard]; exact hε r hr1 hr) hupper hPG (η r)
      (by rw [hGcard]; exact hη r hr1 hr)
    have he : (fun j : G.shifts => G.assignedCore j) = d := by
      funext j
      exact assignedCore_primePatternOfTuple Q a u (middleWindow T z) d hQ hP hsub hsmall hcop hg j
    have hcount : exactPatternCount N G.modulus G.residue G.primes G.shifts
        (fun j => G.assignedCore j) = exactPatternCount N Q a (middleWindow T z) u d := by
      rw [he]
      rfl
    have hprod : (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) =
        ∏ j : u, coreWeight (middleWindow T z) (d j) := by
      apply prod_congr rfl
      intro j _hj
      exact congrArg (coreWeight (middleWindow T z)) (congrFun he j)
    rw [hcount, hprod] at hc
    have hc' : |(exactPatternCount N Q a (middleWindow T z) u d : ℝ) -
        ((N : ℝ) / Q) * ∏ j : u, coreWeight (middleWindow T z) (d j)| ≤
        ((N : ℝ) / Q) * (η r + (η r + 1) * (Real.exp G.eulerLogError - 1)) *
          (∏ j : u, coreWeight (middleWindow T z) (d j)) +
        X ^ (1 / 4 : ℝ) * (Real.log X) ^ (r + 1) := by
      simpa only [G, primePatternOfTuple, hur] using hc
    have hD : tupleSelected u d ⊆ middleWindow T z := by
      intro p hp
      obtain ⟨j, hj⟩ := (mem_tupleSelected_iff u d p).mp hp
      exact hsub j hj
    have hcard := tupleSelected_card_le hg (fun j => (hd j).2.1)
    have heuler := prime_euler_log_error_le hT hD (show u.card ≤ R by omega) hcard
    have hm : 0 ≤ ∏ j : u, coreWeight (middleWindow T z) (d j) :=
      prod_nonneg fun j _ => coreWeight_nonneg (fun p hp => (hP p hp).one_lt.le)
    apply hc'.trans
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by linarith [hη0 r hr])
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    simpa only [PrimePatternGeometry.eulerLogError, G, primePatternOfTuple,
      sieveUniformEulerError] using heuler

#print axioms exact_pattern_relative_euler
#print axioms exact_pattern_relative_core
#print axioms fixed_tuple_sieve_of_relative_hooley

end LambertDigits.Resonance.ZeroBlocks

end 

end LambertSieveKernels

section LambertComponents

/-!
# The base-four zero-block chain

The sieve is evaluated at the control scale `X=N^(3/2)`, while the actual
sample remains `(N,2N]`. The even degree 300000 gives enough relative
accuracy for the explicit constants. Its absolute error has size
`N^(3/8) log(N)^(m+1)`, hence fits the `N^(1/2)` allowance.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Sieve.RelativeSieve

/-- A coarse exponential estimate suffices; no enormous numeric power is evaluated. -/
theorem eb4_sieve_epsilon_le (m : ℕ) (hm : m ≤ 3072) :
    sieveEpsilon m 300000 ≤ 4 * Real.exp (2 * (m : ℝ) - 900000) := by
  have hm' : (m : ℝ) ≤ 3072 := by exact_mod_cast hm
  have he4 : Real.exp 4 ≤ (81 : ℝ) := by
    calc
      Real.exp 4 = (Real.exp 1) ^ 4 := by
        simpa using Real.exp_nat_mul (1 : ℝ) 4
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 4
      _ = 81 := by norm_num
  have hratio : Real.exp 1 * m / (300000 : ℝ) ≤ Real.exp (-3) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 300000)).mpr
    have he : Real.exp 1 = Real.exp (-3) * Real.exp 4 := by
      rw [← Real.exp_add]
      norm_num
    rw [he]
    have hprod : Real.exp 4 * (m : ℝ) ≤ 300000 := by
      have hh := mul_le_mul_of_nonneg_right he4 (Nat.cast_nonneg m)
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-3))
    nlinarith
  unfold sieveEpsilon
  calc
    4 * Real.exp (2 * (m : ℝ)) * (Real.exp 1 * m / (300000 : ℝ)) ^ 300000 ≤
        4 * Real.exp (2 * (m : ℝ)) * (Real.exp (-3)) ^ 300000 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio 300000) (by positivity)
    _ = 4 * Real.exp (2 * (m : ℝ) - 900000) := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat, mul_neg, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

theorem eb4_sieve_epsilon_small (m : ℕ) (hm : m ≤ 3072) :
    sieveEpsilon m 300000 ≤ 1 := by
  have hm' : (m : ℝ) ≤ 3072 := by exact_mod_cast hm
  have he : 4 * Real.exp (-4) ≤ (1 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)])
      (Real.exp_nonneg (-4))
    rw [← Real.exp_add] at hh
    norm_num at hh ⊢
    exact hh
  apply (eb4_sieve_epsilon_le m hm).trans
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem eb4_sieve_epsilon_allowance (m : ℕ) (hm : m ≤ 3072) :
    sieveEpsilon m 300000 / 2 ≤ aFundamentalError 1769472 (1 / 2) m := by
  have hε0 := sieve_epsilon_nonneg m 300000
  have hfirst : sieveEpsilon m 300000 / 2 ≤ sieveEpsilon m 300000 := by linarith
  apply hfirst.trans ((eb4_sieve_epsilon_le m hm).trans ?_)
  unfold aFundamentalError
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have he : Real.exp (2 * (m : ℝ) - 900000) ≤
      Real.exp (9 * (m : ℝ) - 1769472 * (1 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul (by norm_num : (4 : ℝ) ≤ 1024) he
    (Real.exp_nonneg _) (by norm_num)

/-- The enlarged control scale satisfies the literal sieve-level restriction. -/
theorem eb4_sieve_level {N : ℕ} (hN : 1 ≤ N) :
    (primeWindowCutoff 1769472 N : ℝ) ≤
      ((N : ℝ) ^ (3 / 2 : ℝ)) ^ ((8 * (300000 : ℝ) + 16)⁻¹) := by
  apply (primeWindowCutoff_le 1769472 N).trans
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- Uniform absorption of all fixed-order absolute remainders. -/
theorem eb4_sieve_absolute_eventually (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r ≤ R,
      ((N : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 4 : ℝ) *
        (Real.log ((N : ℝ) ^ (3 / 2 : ℝ))) ^ (r + 1) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hlim := (logFactor_div_rpow_tendsto_zero (R + 1)
    (by norm_num : (0 : ℝ) < 1 / 8)).const_mul ((3 / 2 : ℝ) ^ (R + 1))
  simp only [mul_zero] at hlim
  have hlim' := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlim', eventually_ge_atTop 1] with N hsmall hN r hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog0 := Real.log_natCast_nonneg N
  have hfactor : 1 ≤ sieveLogFactor N := sieveLogFactor_one_le N
  have hmain : (3 / 2 : ℝ) ^ (R + 1) * sieveLogFactor N ^ (R + 1) ≤
      (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hh := (div_lt_one (Real.rpow_pos_of_pos hNpos (1 / 8 : ℝ))).mp
      (show ((3 / 2 : ℝ) ^ (R + 1) * sieveLogFactor N ^ (R + 1)) /
          (N : ℝ) ^ (1 / 8 : ℝ) < 1 by simpa only [mul_div_assoc] using hsmall)
    exact hh.le
  have hlog : Real.log ((N : ℝ) ^ (3 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.log (N : ℝ) :=
    Real.log_rpow hNpos _
  have hlogupper : (Real.log ((N : ℝ) ^ (3 / 2 : ℝ))) ^ (r + 1) ≤
      (3 / 2 : ℝ) ^ (R + 1) * sieveLogFactor N ^ (R + 1) := by
    rw [hlog, ← mul_pow]
    apply (pow_le_pow_left₀ (by positivity)
      (show (3 / 2 : ℝ) * Real.log (N : ℝ) ≤ (3 / 2 : ℝ) * sieveLogFactor N by
        unfold sieveLogFactor; linarith) (r + 1)).trans
    exact pow_le_pow_right₀ (by nlinarith : (1 : ℝ) ≤ (3 / 2 : ℝ) * sieveLogFactor N)
      (by omega)
  calc
    _ ≤ ((N : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left (hlogupper.trans hmain) (Real.rpow_nonneg (by positivity) _)
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      norm_num

/-- The sieve input. -/
theorem eb4_sieveInput : ∃ K : ℝ, EB4.SieveInput K := by
  have hcap : ∀ᶠ N in atTop,
      ((2 * EB4.shiftWindow N : ℕ) : ℝ) ≤ (204 : ℝ) * farTailLogScale N := by
    filter_upwards [EB4.shiftWindow_linear] with N hN
    push_cast
    linarith
  obtain ⟨Ke, hKe, he⟩ := exists_uniform_sieve_euler_relative
    1769472 (1 / 2) 3072 (fun N => 2 * EB4.shiftWindow N) (by norm_num : (0 : ℝ) ≤ 204) hcap
  let K : ℝ := max 1 Ke
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKeK : Ke ≤ K := le_max_right _ _
  refine ⟨K, ⟨by linarith, ?_⟩⟩
  have hlogN : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  let T₀ : ℕ := ⌈max (2 * (3072 : ℝ)) sieveThreshold⌉₊
  filter_upwards [EB4.modulus_geometry_eventually, he, eb4_sieve_absolute_eventually 3072,
    cubicSmallCutoff_eventually_ge T₀, cubicSmallCutoff_eventually_ge 1,
    hlogN, eventually_ge_atTop 1] with N hgeo hrel habs hT₀ hT hlog hN
  have hcop : ∀ p ∈ middleWindow (cubicSmallCutoff N) (EB4.middleCutoff N),
      Nat.Coprime (cubicPrimeModulus N) p := by
    intro p hp
    have hh := mem_filter.mp hp
    exact smallHeightModulus_coprime_prime hh.2 (mem_Ioc.mp hh.1).1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : 1 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hXlog : 2 ≤ Real.log ((N : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [Real.log_rpow hNpos]
    linarith
  have hz : 1 ≤ (EB4.middleCutoff N : ℝ) := by
    exact_mod_cast hT.trans hgeo.2.2.1
  have hprimeLower : max (2 * (3072 : ℝ)) sieveThreshold ≤ (cubicSmallCutoff N : ℝ) := by
    have hceil : max (2 * (3072 : ℝ)) sieveThreshold ≤ (T₀ : ℝ) := by
      change max (2 * (3072 : ℝ)) sieveThreshold ≤
        (⌈max (2 * (3072 : ℝ)) sieveThreshold⌉₊ : ℝ)
      exact Nat.le_ceil _
    exact hceil.trans (Nat.cast_le.mpr hT₀)
  have hf := fixed_tuple_sieve_of_relative_hooley
    (N := N) (Q := cubicPrimeModulus N) (J := EB4.shiftWindow N)
    (T := cubicSmallCutoff N) (z := EB4.middleCutoff N) (cap := 2 * EB4.shiftWindow N)
    (R := 3072) (k := 300000) (cut := EB4.productCutoff N)
    (X := (N : ℝ) ^ (3 / 2 : ℝ)) (aFundamentalError 1769472 (1 / 2))
    (cubicPrimeModulus_pos N) (by omega) hgeo.2.1 hX hXlog hz
    (by exact ⟨150000, by omega⟩) (by norm_num)
    (fun r _ hr => eb4_sieve_epsilon_small r hr)
    (fun r _ hr => eb4_sieve_epsilon_allowance r hr)
    (fun r _ => (aFundamentalError_pos _ _ _).le)
    (eb4_sieve_level hN) hprimeLower hcop
  apply fixedTupleSieve_mono_errors hf
    (fun p hp => (mem_filter.mp hp).2.one_lt.le)
  · intro r hr
    apply (hrel r hr).trans
    unfold aSieveRelative
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hKeK (farTailLogScale_nonneg N))
  · intro r hr
    apply (habs r hr).trans
    unfold sieveAbsolute
    have hfactor : 1 ≤ sieveLogFactor N ^ r := one_le_pow₀ (sieveLogFactor_one_le N)
    have hNr : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h₁ := mul_le_mul_of_nonneg_right hK1 hNr
    have h₂ := mul_le_mul_of_nonneg_left hfactor (mul_nonneg (by linarith : 0 ≤ K) hNr)
    nlinarith

/-- Unconditional nonnormality of the actual Lambert series in base four. -/
theorem lambert_four_not_normal :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 4 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4) := by
  obtain ⟨K, hK⟩ := eb4_sieveInput
  exact EB4.erdosBorwein_four_not_normal_of_sieve hK

/-- The Lambert resonance endpoint, with the base-four
input discharged above and the complementary argument supplying all larger powers. -/
theorem lambert_resonant_without_assumptions {t : ℕ} (ht : 2 ≤ t) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ t) (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (2 ^ t)) := by
  by_cases ht2 : t = 2
  · subst t
    simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using lambert_four_not_normal
  · exact LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein_pow_two_not_normal (by omega)

#print axioms eb4_sieveInput
#print axioms lambert_four_not_normal
#print axioms lambert_resonant_without_assumptions

end LambertDigits.Resonance.ZeroBlocks

end 

end LambertComponents

#check @LambertDigits.Resonance.ZeroBlocks.fixed_tuple_sieve_of_relative_hooley
#check @LambertDigits.Resonance.ZeroBlocks.eb4_sieveInput
#check @LambertDigits.Resonance.ZeroBlocks.lambert_four_not_normal
#check @LambertDigits.Resonance.ZeroBlocks.lambert_resonant_without_assumptions
