import LambertDigits.Foundations.Canonical.Resonance_Geometry.Events
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Assumptions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Limits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.GrowthWitness

/-!
# Actual exceptions x2--x4, with their literal finite arithmetic inputs

The exceptional sets here are exactly the sets used in `Window.deterministic`.
The factorial and Rankin quantities are explicit finite prime sums.  No
probabilistic model, independence hypothesis, or null-block conclusion occurs
in the assumptions of these arithmetic inequalities.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant

namespace Window

/-- The actual active primes in the finite interval `(w,z]`. -/
def middlePrimes {a : ℕ} (f : Window) (d : MStarData a) : Finset ℕ :=
  f.z.primesLE.filter (fun p => p ∈ d.P₀ ∧ f.w < p)

/-- All possible upper active prime divisors of positive `m ≤ X`. -/
def upperPrimes {a : ℕ} (f : Window) (d : MStarData a) (X : ℕ) : Finset ℕ :=
  X.primesLE.filter (fun p => p ∈ d.P₀ ∧ f.z < p)

def factorialTail {a : ℕ} (f : Window) (d : MStarData a) (X : ℕ) : ℝ :=
  (∑ p ∈ f.upperPrimes d X, (1 : ℝ) / p) ^ (f.Δ + 1) /
    ((f.Δ + 1).factorial : ℝ)

def rankinTail {a : ℕ} (f : Window) (d : MStarData a) (η : ℝ) : ℝ :=
  Real.exp ((∑ p ∈ f.middlePrimes d, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) -
    η * Real.log f.cut)

lemma factorialTail_nonneg {a : ℕ} (f : Window) (d : MStarData a) (X : ℕ) :
    0 ≤ f.factorialTail d X := by
  unfold factorialTail
  positivity

lemma rankinTail_nonneg {a : ℕ} (f : Window) (d : MStarData a) (η : ℝ) :
    0 ≤ f.rankinTail d η := (Real.exp_pos _).le

lemma upperActivePrimes_eq {a : ℕ} (f : Window) (d : MStarData a)
    {m X : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    d.upperActivePrimes f.z m = (f.upperPrimes d X).filter (fun p => p ∣ m) := by
  ext p
  simp only [MStarData.upperActivePrimes, upperPrimes, mem_filter,
    Nat.mem_primesLE, Nat.support_factorization, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdiv, hm0⟩, hP, hpz⟩
    exact ⟨⟨⟨(Nat.le_of_dvd hm hdiv).trans hmX, hp⟩, hP, hpz⟩, hdiv⟩
  · rintro ⟨⟨⟨hpX, hp⟩, hP, hpz⟩, hdiv⟩
    exact ⟨⟨hp, hdiv, hm.ne'⟩, hP, hpz⟩

lemma activeCore_eq {a : ℕ} (f : Window) (d : MStarData a)
    {m : ℕ} (hm : 0 < m) :
    d.activeCore f.w f.z m =
      primeProduct ((f.middlePrimes d).filter (fun p => p ∣ m)) := by
  unfold MStarData.activeCore primeProduct
  rw [d.activeCorePrimes_eq_window_filter hm]
  rfl

/-- Actual (x2), with active upper primes and the correct small exponent. -/
theorem x2_frequency_le {a c N : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (r t : ℕ) (ht : 0 < t) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x2 d c r t) N ≤
      3 * ((f.width t : ℝ) / t + 2) * d.residueHeightMeanBound c *
        f.factorialTail d (3 * N) := by
  have hraw := d.trueHit_prime_overflow_count_le hc f.w hS (f.upperPrimes d (3 * N))
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => hwz.trans_lt (mem_filter.mp hp).2.2)
    (Ioc 0 f.S) (fun j hj => (mem_Ioc.mp hj).2.trans hSN)
    t r (f.width t) (f.Δ + 1) ht
    (fun m => r * d.residueGamma f.w m) (d.activeCoreCount f.w f.z)
    (d.upperActiveCount f.z)
  have hsub : (Ioc N (2 * N)).filter (f.x2 d c r t) ⊆
      (Ioc N (2 * N)).filter (fun n => ∃ j ∈ Ioc 0 f.S,
        f.Δ + 1 ≤ ((f.upperPrimes d (3 * N)).filter (fun p => p ∣ n + j)).card ∧
          LambertDigits.Digits.Foundation.Resonant.trueHit (t * j) (r * d.residueGamma f.w (n + j)) r
            (d.activeCoreCount f.w f.z (n + j)) (d.upperActiveCount f.z (n + j))
            (f.width t) (d.residueHeight c f.w (n + j))) := by
    intro n hn
    obtain ⟨hnI, hreg, j, hj, hhit, hF⟩ := mem_filter.mp hn
    have hm : 0 < n + j := by have := (mem_Ioc.mp hj).1; omega
    have hmX : n + j ≤ 3 * N := by
      have := (mem_Ioc.mp hnI).2
      have := (mem_Ioc.mp hj).2.trans hSN
      omega
    refine mem_filter.mpr ⟨hnI, j, hj, ?_, hhit.2⟩
    rw [← f.upperActivePrimes_eq d hm hmX]
    change f.Δ + 1 ≤ d.upperActiveCount f.z (n + j)
    omega
  have hcard : (((Ioc N (2 * N)).filter (f.x2 d c r t)).card : ℝ) ≤ _ :=
    le_trans (by exact_mod_cast card_le_card hsub) hraw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
  apply (div_le_div_of_nonneg_right hcard hNr.le).trans_eq
  unfold factorialTail
  push_cast
  field_simp
  <;> ring

/-- Actual (x3), on precisely the same supported buffered hit event as Z. -/
theorem x3_frequency_le {a c N : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (r t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x3 d c r t) N ≤
      3 * (((f.width t + r * f.Δ : ℕ) : ℝ) / t + 2) *
        d.residueHeightMeanBound c * f.rankinTail d η := by
  have hraw := d.bufferedHit_core_tail_count_le hc hN f.w hS (f.middlePrimes d)
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2.2)
    (Ioc 0 f.S) (fun j hj => (mem_Ioc.mp hj).2.trans hSN)
    t r (f.width t) f.Δ ht (fun m => r * d.residueGamma f.w m)
    (d.activeCoreCount f.w f.z) hη hcut
  have hsub : (Ioc N (2 * N)).filter (f.x3 d c r t) ⊆
      (Ioc N (2 * N)).filter (fun n => ∃ j ∈ Ioc 0 f.S,
        f.cut < (primeProduct ((f.middlePrimes d).filter (fun p => p ∣ n + j)) : ℝ) ∧
          LambertDigits.Digits.Foundation.Resonant.bufferedHit (t * j) (r * d.residueGamma f.w (n + j)) r
            (d.activeCoreCount f.w f.z (n + j)) (f.width t)
            (d.residueHeight c f.w (n + j)) f.Δ) := by
    intro n hn
    obtain ⟨hnI, hreg, j, hj, hhit, hD⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnI, j, hj, ?_, hhit.2⟩
    rw [← f.activeCore_eq d (by have := (mem_Ioc.mp hj).1; omega)]
    exact hD
  have hcard : (((Ioc N (2 * N)).filter (f.x3 d c r t)).card : ℝ) ≤ _ :=
    le_trans (by exact_mod_cast card_le_card hsub) hraw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
  apply (div_le_div_of_nonneg_right hcard hNr.le).trans_eq
  unfold rankinTail
  push_cast
  field_simp
  <;> ring

/-- Unweighted actual upper-prime overflow; the constant weight 1 is retained. -/
theorem upper_count_le {a : ℕ} (f : Window) (d : MStarData a) (X : ℕ) :
    (((Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m)).card : ℝ) ≤
      (X : ℝ) * f.factorialTail d X := by
  have heq : (Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m) =
      (Ioc 0 X).filter (fun m => f.Δ + 1 ≤
        ((f.upperPrimes d X).filter (fun p => p ∣ m)).card) := by
    apply filter_congr
    intro m hm
    rw [← f.upperActivePrimes_eq d (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2]
    change f.Δ < d.upperActiveCount f.z m ↔ f.Δ + 1 ≤ d.upperActiveCount f.z m
    omega
  rw [heq]
  have hh := weighted_prime_overflow_le (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi)
    (f.upperPrimes d X) (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp i hi => by simp at hi) X (f.Δ + 1)
  simpa [divisorWeight, divisorWeightMass, factorialTail, mul_div_assoc] using hh

/-- Unweighted actual core overflow, with the literal active-core Rankin sum. -/
theorem core_count_le {a X : ℕ} (f : Window) (d : MStarData a) (hX : 0 < X)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    (((Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ))).card : ℝ) ≤
      (X : ℝ) * f.rankinTail d η := by
  have heq : (Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ)) =
      (Ioc 0 X).filter (fun m => f.cut <
        (primeProduct ((f.middlePrimes d).filter (fun p => p ∣ m)) : ℝ)) := by
    apply filter_congr
    intro m hm
    rw [f.activeCore_eq d (mem_Ioc.mp hm).1]
  rw [heq]
  have hh := weighted_core_tail_fraction_le_exp (∅ : Finset ℕ) (fun _ => 1)
    (fun _ => 0) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
    (f.middlePrimes d) (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp i hi => by simp at hi) hη hcut hX
  simp [divisorWeight, divisorWeightMass] at hh
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hh' := (div_le_iff₀ hXr).mp hh
  simpa only [rankinTail, mul_comm, sum_sub_distrib] using hh'

lemma bad_integer_count_le {a X : ℕ} (f : Window) (d : MStarData a) (hX : 0 < X)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    (((Ioc 0 X).filter (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut))).card : ℝ) ≤
      (X : ℝ) * (f.factorialTail d X + f.rankinTail d η) := by
  have heq : (Ioc 0 X).filter (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut)) =
      (Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m) ∪
        (Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ)) := by
    ext m
    simp only [mem_filter, mem_union, not_and_or, not_le]
    tauto
  rw [heq]
  have hh : (((Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m) ∪
      (Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ))).card : ℝ) ≤
      (((Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m)).card : ℝ) +
        (((Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ))).card : ℝ) := by
    exact_mod_cast card_union_le _ _
  exact (hh.trans (add_le_add (f.upper_count_le d X)
    (f.core_count_le d hX hη hcut))).trans_eq (by ring)

/-- Intrinsic profile used for the roleswap m=n+j in (x4). It agrees with
`smallBadSum` on every regular n, and is nonnegative also off that set. -/
def smallBadProfile {a : ℕ} (f : Window) (d : MStarData a)
    (c r t n : ℕ) : ℝ :=
  aSmallBadSum c t r (f.width t) f.Δ f.cut
    (fun j => (d.residueUnit f.w (n + j)).natAbs)
    (fun j => r * d.residueGamma f.w (n + j))
    (fun j => d.residueHeight c f.w (n + j))
    (fun j => d.upperActiveCount f.z (n + j))
    (fun j => d.activeCorePrimes f.w f.z (n + j)) f.S

lemma smallBadProfile_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t n : ℕ) : 0 ≤ f.smallBadProfile d c r t n :=
  aSmallBadSum_nonneg _ _ _ _ _ _ _ _ _ _ _ _

lemma abs_siteTerm_eq {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 0 < c) (t n j : ℕ) (hj : 0 < j) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : regularSite f.w (n + j)) :
    |siteTerm (c ^ t) d.coeff n j| =
      ((d.residueUnit f.w (n + j)).natAbs : ℝ) *
        (c : ℝ) ^ f.exponent d r (n + j) / (c : ℝ) ^ (t * j) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [f.siteTerm_eq d t n j hj hwz hS hreg]
  simp only [abs_div, abs_mul, abs_of_pos (pow_pos hcR _),
    Nat.cast_natAbs, Int.cast_abs]

/-- This is the exact bridge from the signed coefficient sum in (x4) to
its intrinsic, nonnegative geometric column profile. -/
lemma smallBadSum_eq_profile {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 0 < c) (t n : ℕ) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : IsRegular f.w f.S n) :
    f.smallBadSum d t n = f.smallBadProfile d c r t n := by
  unfold smallBadSum smallBadProfile aSmallBadSum
  apply sum_congr rfl
  intro j hj
  simp only [small, retained, exponent, MStarData.activeCoreCount,
    MStarData.activeCore, primeProduct]
  split_ifs
  · simpa only [exponent, MStarData.activeCoreCount] using
      f.abs_siteTerm_eq d hc t n j (mem_Ioc.mp hj).1 hwz hS (hreg j hj)
  · rfl

/-- The sum over n of the literal (x4) profile is bounded after the
roleswap, so no factor S is lost by a union bound over small sites. -/
theorem smallBadProfile_mean_le {a c N : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (r t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    dyadicMean N (f.smallBadProfile d c r t) ≤
      3 / (c : ℝ) ^ f.width t * (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have hu (m : ℕ) (_hm : m ∈ Ioc 0 (3 * N)) :
      (d.residueUnit f.w m).natAbs ≤ c ^ d.residueHeight c f.w m := by
    have h := d.residueHeight_abs_bound hc f.w m
    have h' : ((d.residueUnit f.w m).natAbs : ℝ) ≤ (c : ℝ) ^ d.residueHeight c f.w m := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h
    exact_mod_cast h'
  have hr := small_bad_sum_reversal hSN c t r (f.width t) f.Δ f.cut hc ht
    (fun m => (d.residueUnit f.w m).natAbs) (fun m => r * d.residueGamma f.w m)
    (d.residueHeight c f.w) (d.upperActiveCount f.z)
    (d.activeCorePrimes f.w f.z) hu
  have hb := f.bad_integer_count_le d (show 0 < 3 * N by omega) hη hcut
  change (∑ n ∈ Ioc N (2 * N), f.smallBadProfile d c r t n) ≤
    (((Ioc 0 (3 * N)).filter (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut))).card : ℝ) / (c : ℝ) ^ f.width t at hr
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := hr.trans (div_le_div_of_nonneg_right hb (pow_nonneg hcR.le _))
  unfold dyadicMean
  apply (div_le_div_of_nonneg_right hsum hNR.le).trans_eq
  push_cast
  field_simp
  <;> ring

/-- Actual (x4), with signed coefficients and the exact quarter threshold. -/
theorem x4_frequency_le {c r N : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x4 d t) N ≤
      12 / (c : ℝ) ^ (t * f.L₀) *
        (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have hc0 : 0 < c := by omega
  have hmono := dyadicFrequency_mono (P := f.x4 d t)
    (Q := fun n => f.threshold c t ≤ f.smallBadProfile d c r t n)
    (fun n hn => by
      change IsRegular f.w f.S n ∧ f.threshold c t ≤ f.smallBadSum d t n at hn
      rw [f.smallBadSum_eq_profile d hc0 t n hwz hS hn.1] at hn
      exact hn.2) N
  have hm := dyadic_markov N (f.smallBadProfile d c r t)
    (f.threshold_pos hc0 t) (fun n _ => f.smallBadProfile_nonneg d c r t n)
  rw [dyadicMean_indicator] at hm
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (fun n => f.threshold c t ≤ f.smallBadProfile d c r t n) N ≤
    dyadicMean N (f.smallBadProfile d c r t) / f.threshold c t at hm
  have hb := f.smallBadProfile_mean_le d hc hN hSN r t ht hη hcut
  apply (hmono.trans (hm.trans (div_le_div_of_nonneg_right hb
    (f.threshold_pos hc0 t).le))).trans_eq
  unfold threshold width
  rw [Nat.cast_pow, Nat.mul_add, pow_add, ← pow_mul]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  field_simp
  <;> ring

lemma one_le_heightMeanBound {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) : 1 ≤ d.residueHeightMeanBound c := by
  have h := WeightedHeight.mass_le d hc f.w 0
  have h0 : 0 ≤ WeightedHeight.mass d c f.w 0 :=
    divisorWeightMass_nonneg _ _ _ (fun i _ => WeightedHeight.coefficient_nonneg d hc i)
  linarith

/-- Finite version of `zero:exc`, still with its literal factorial/Rankin
budgets. The first exception is charged exactly once. -/
theorem exceptional_frequency_le {c r N : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.exceptional d t) N ≤ LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x1 d t) N +
      3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
        d.residueHeightMeanBound c *
          (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have h2 := f.x2_frequency_le d hc hN hSN hwz hS r t ht
  have h3 := f.x3_frequency_le d hc hN hSN hS r t ht hη hcut
  have h4 := f.x4_frequency_le d hc hN hSN hwz hS t ht hη hcut
  have hX := dyadicFrequency_or_le (f.x1 d t)
    (fun n => f.x2 d c r t n ∨ f.x3 d c r t n ∨ f.x4 d t n) N
  have h23 := dyadicFrequency_or_le (f.x2 d c r t)
    (fun n => f.x3 d c r t n ∨ f.x4 d t n) N
  have h34 := dyadicFrequency_or_le (f.x3 d c r t) (f.x4 d t) N
  have hH := f.one_le_heightMeanBound d hc
  have hf := f.factorialTail_nonneg d (3 * N)
  have hk := f.rankinTail_nonneg d η
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hwidth : (f.width t : ℝ) / t = ((f.L + f.L₀ : ℕ) : ℝ) := by
    unfold width
    push_cast
    field_simp
  have hwidth' : ((f.width t + r * f.Δ : ℕ) : ℝ) / t =
      ((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ := by
    rw [Nat.cast_add, add_div, hwidth, Nat.cast_mul]
    ring
  rw [hwidth] at h2
  rw [hwidth'] at h3
  have hpow : 1 ≤ (c : ℝ) ^ (t * f.L₀) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ c by omega))
  have h12 : 12 / (c : ℝ) ^ (t * f.L₀) ≤ (12 : ℝ) := by
    simpa only [div_one] using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (0 : ℝ) < 1) hpow
  have h4' : LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x4 d t) N ≤
      12 * (f.factorialTail d (3 * N) + f.rankinTail d η) :=
    h4.trans (mul_le_mul_of_nonneg_right h12 (add_nonneg hf hk))
  have hR : 0 ≤ (r : ℝ) / t * f.Δ := by positivity
  have hL : 0 ≤ ((f.L + f.L₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsumH : 0 ≤ (d.residueHeightMeanBound c - 1) *
      (f.factorialTail d (3 * N) + f.rankinTail d η) :=
    mul_nonneg (sub_nonneg.mpr hH) (add_nonneg hf hk)
  have hcross1 : 0 ≤ ((f.L + f.L₀ : ℕ) : ℝ) * d.residueHeightMeanBound c *
      f.factorialTail d (3 * N) := by positivity
  have hcross2 : 0 ≤ (r : ℝ) / t * f.Δ * d.residueHeightMeanBound c *
      f.factorialTail d (3 * N) := by positivity
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (fun n => f.x1 d t n ∨ f.x2 d c r t n ∨
    f.x3 d c r t n ∨ f.x4 d t n) N ≤ _
  nlinarith

#print axioms x2_frequency_le
#print axioms x3_frequency_le
#print axioms x4_frequency_le
#print axioms exceptional_frequency_le

end Window

/-- The complete Step 2 contract: literal scales, the actual four exceptions,
weighted arithmetic bounds, and their fixed paper error budgets. -/
theorem exceptions_combination : exceptionsCombination := by
  intro c r t hc hr ht d ε hε hε1
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  obtain ⟨η, hη, hη1, hsmallGrowth, hK, hηliteral, hx1⟩ :=
    exists_literal_x1_growth_exponent d
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hgeom : ∀ᶠ N : ℕ in atTop,
      (paperWindow c r t ε η L N).w ≤ (paperWindow c r t ε η L N).z ∧
        ∀ p ∈ d.S₀, p ≤ (paperWindow c r t ε η L N).w := by
    filter_upwards [Parameter.smallCutoff_le_primeCutoff_eventually hL,
      resonanceSmallCutoff_tendsto_atTop.eventually_ge_atTop (d.S₀.sup id)]
      with N hwz hS
    constructor
    · simpa only [paperWindow, Parameter.primeCutoff, Parameter.upperCutoff, one_div] using hwz
    · intro p hp
      exact (Finset.le_sup hp).trans hS
  refine ⟨hgeom, ?_⟩
  intro τ hτ
  have hthreshold : (((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4 =
      1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) := by
    simp only [one_div, mul_inv_rev, div_eq_mul_inv, one_mul]
  have h1 : Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      ((paperWindow c r t ε η L N).x1 d t) N) atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (firstException (resonanceSmallCutoff N) (Parameter.window (c ^ t) η N)
        (c ^ t) d.coeff ((((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4)) N) atTop (𝓝 0)
    simpa only [hthreshold] using hx1 (c ^ t) hB L
  have hsmall : ∀ᶠ N : ℕ in atTop,
      LambertDigits.Resonance.ZeroBlocks.dyadicFrequency ((paperWindow c r t ε η L N).x1 d t) N < τ :=
    h1.eventually (gt_mem_nhds hτ)
  filter_upwards [hgeom, hsmall, Parameter.window_le_nat_eventually hB hη,
    Parameter.factorial_tail_eventually_le_rho1 ε t r hL,
    Parameter.rankin_tail_eventually_le_rho2 hL, eventually_ge_atTop (2 : ℕ)]
    with N hgeo hx hSN hfact hrank hN
  let f := paperWindow c r t ε η L N
  have hf : f.factorialTail d (3 * N) ≤ Parameter.rho1 ε t r L := by
    apply hfact (f.upperPrimes d (3 * N))
    intro p hp
    obtain ⟨hpX, hP, hpz⟩ := mem_filter.mp hp
    obtain ⟨hp3N, hprime⟩ := Nat.mem_primesLE.mp hpX
    refine ⟨hprime, ?_, hp3N⟩
    simpa only [f, paperWindow, Parameter.primeCutoff, Parameter.upperCutoff, one_div] using hpz
  have hk : f.rankinTail d (Parameter.rankinTilt L N) ≤ Parameter.rho2 L := by
    apply hrank (f.middlePrimes d)
    intro p hp
    simpa only [f, paperWindow, Parameter.primeCutoff, Parameter.upperCutoff, one_div]
      using (mem_filter.mp hp).1
  have htilt : 0 ≤ Parameter.rankinTilt L N := Parameter.rankinTilt_nonneg hL hN
  have hcut : 0 < f.cut := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega)) _
  have hbound := f.exceptional_frequency_le d hc (by omega) hSN hgeo.1 hgeo.2 t
    (by omega) htilt hcut
  have hcoef : 0 ≤ 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound c := by
    have hH := f.one_le_heightMeanBound d hc
    positivity
  have herror := mul_le_mul_of_nonneg_left (add_le_add hf hk) hcoef
  have hpaper : 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound c * (f.factorialTail d (3 * N) +
        f.rankinTail d (Parameter.rankinTilt L N)) ≤
      Parameter.beta (c ^ t) ε (heightBudget d c) t r L := by
    simpa only [f, paperWindow, Parameter.beta, Parameter.extendedLength,
      residueHeightMeanBound_eq] using herror
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.exceptional d t) N ≤ _
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x1 d t) N < τ at hx
  linarith

#print axioms exceptions_combination

end LambertDigits.Resonance.Geometry
