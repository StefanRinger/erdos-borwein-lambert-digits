import LambertDigits.Profiles.Adaptive.PositiveSourceTransfer
import LambertDigits.Profiles.Adaptive.AdaptiveReadRates
import LambertDigits.Profiles.Adaptive.AdaptiveMomentFirst
import LambertDigits.Foundations.Canonical.Foundations_Entropy.RemainderMean
import LambertDigits.Foundations.Canonical.Foundations_Entropy.RealRemainderSample
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts

/-! # Exact first remainder moments in every actual AP
Selective profile-independent proofs; the source interval is the literal real (N,2N].
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.Remainder
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), all primes omitted by the actual window below a real cutoff.
-/
def omittedPrimesBelow (P : Finset ℕ) (x : ℝ) : Finset ℕ := (⌊x⌋₊).primesLE \ P

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
def naturalAPSample (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) : Sample ℕ :=
  Sample.uniformOn (residueClassesSample N Q s) (residue_classes_sample_nonempty hQ hN s)

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem naturalAPMeanEqProgression {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (F : ℕ → ℝ) :
    (naturalAPSample N Q s hQ hN).mean F =
      (progressionSample N Q s.val hQ hN).mean (fun z => F z.toNat) := by
  have hN0 : 0 ≤ N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  simp only [naturalAPSample, progressionSample, Sample.mean, Sample.uniformOn]
  rw [← residue_classes_sample_int_image hN0 hQ s,
    card_image_of_injective _ hinj, sum_image (fun _ _ _ _ h => hinj h)]
  simp only [Int.toNat_natCast]

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem progressionDivisorMeanLe {N : ℝ} {Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hq : 0 < q)
    (hcop : Nat.Coprime Q q) (s : Fin Q) (t : ℕ) :
    (naturalAPSample N Q s hQ hN).mean
      (fun n => if q ∣ n + t then (1 : ℝ) else 0) ≤
        1 / (q : ℝ) + 2 * (Q : ℝ) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  let a := progressionStart N Q s.val
  let b := progressionStop N Q s.val
  have hab : a < b := progressionStart_lt_stop hQ hN s.val
  have hlength : N / (2 * (Q : ℝ)) ≤ (b : ℝ) - a :=
    (progression_length_bounds hQ hN s.val).1
  have herror := intervalSample_mean_dvd a b hab Q q
    ((s.val : ℤ) + (t : ℤ)) hq hcop
  have hinv : 1 / ((b : ℝ) - a) ≤ 2 * (Q : ℝ) / N := by
    calc
      _ ≤ 1 / (N / (2 * (Q : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) hlength
      _ = _ := by field_simp [hQr.ne', hNp.ne']
  rw [naturalAPMeanEqProgression hQ hN]
  calc
    _ = (progressionSample N Q s.val hQ hN).mean
        (fun z => if (q : ℤ) ∣ z + (t : ℤ) then (1 : ℝ) else 0) := by
      apply Sample.mean_congr
      intro z hz
      change z ∈ progressionSet N Q s.val at hz
      rw [← residue_classes_sample_int_image hNp.le hQ s] at hz
      obtain ⟨n, _hn, rfl⟩ := mem_image.mp hz
      simp only [Int.toNat_natCast, ← Int.natCast_add, Int.natCast_dvd_natCast]
    _ = (intervalSample a b hab).mean
        (fun k => if (q : ℤ) ∣ (Q : ℤ) * k + ((s.val : ℤ) + (t : ℤ))
          then (1 : ℝ) else 0) := by
      rw [progressionSample_mean_eq hQ hN]
      simp only [a, b, add_assoc]
    _ ≤ 1 / (q : ℝ) + 1 / ((b : ℝ) - a) := by
      linarith [(abs_le.mp herror).2]
    _ ≤ 1 / (q : ℝ) + 2 * (Q : ℝ) / N := add_le_add le_rfl hinv

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem progressionPrimeDivisorMeanLe {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (a : Fin Q) (t : ℕ)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p) :
    (naturalAPSample N Q a hQ hN).mean
      (fun n => (divisorCount P (n + t) : ℝ)) ≤
        (∑ p ∈ P, (1 : ℝ) / p) + 2 * (Q : ℝ) * (P.card : ℝ) / N := by
  let S := naturalAPSample N Q a hQ hN
  calc
    _ = S.mean (fun n => ∑ p ∈ P, if p ∣ n + t then (1 : ℝ) else 0) := by
      apply S.mean_congr
      intro n _hn
      simp only [divisorCount, card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ P, S.mean (fun n => if p ∣ n + t then (1 : ℝ) else 0) := S.mean_sum P _
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ) + 2 * (Q : ℝ) / N) := by
      apply sum_le_sum
      intro p hp
      exact progressionDivisorMeanLe hQ hN (hprime p hp).pos (hcop p hp) a t
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      ring

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem progressionRemainderMeanFinite {N : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (a : Fin Q)
    (inside : Finset ℕ) (t X : ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → Nat.Coprime Q p)
    (hsize : ∀ n ∈ residueClassesSample N Q a, 1 ≤ n + t ∧ n + t ≤ X) :
    (naturalAPSample N Q a hQ hN).mean
      (fun n => (remainderCount D inside (n + t) : ℝ)) ≤
        (∑ p ∈ (outsideTo D inside X).filter (fun p : ℕ => p ≤ Nat.sqrt X),
          (1 : ℝ) / p) + 2 * (Q : ℝ) * (Nat.sqrt X : ℝ) / N + 1 := by
  let S := naturalAPSample N Q a hQ hN
  let P := outsideTo D inside X
  let U : Finset ℕ := P.filter (fun p : ℕ => p ≤ Nat.sqrt X)
  let T : Finset ℕ := P.filter (fun p : ℕ => ¬ p ≤ Nat.sqrt X)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2.1
  have hcopP (p : ℕ) (hp : p ∈ P) : Nat.Coprime Q p := by
    obtain ⟨hpX, hp, hpD, hpI⟩ := mem_filter.mp hp
    exact hcop p hp hpD hpI (by have := mem_range.mp hpX; omega)
  have hsplit (n : ℕ) : divisorCount P (n + t) =
      divisorCount U (n + t) + divisorCount T (n + t) := by
    have hh := card_filter_add_card_filter_not
      (s := P.filter (fun p : ℕ => p ∣ n + t)) (fun p : ℕ => p ≤ Nat.sqrt X)
    simpa only [divisorCount, U, T, filter_filter, and_comm] using hh.symm
  have hlarge (n : ℕ) (hn : n ∈ S.s) : divisorCount T (n + t) ≤ 1 :=
    large_prime_divisors_card_le_one T
      (fun p hp => hprime p (mem_filter.mp hp).1)
      (Nat.ne_of_gt (hsize n hn).1) (hsize n hn).2
      (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have hpoint : ∀ n ∈ S.s, (remainderCount D inside (n + t) : ℝ) ≤
      (divisorCount U (n + t) : ℝ) + 1 := by
    intro n hn
    rw [remainder_count_eq_divisor_count inside (hsize n hn).1 (hsize n hn).2]
    have hnat : divisorCount P (n + t) ≤ divisorCount U (n + t) + 1 := by
      rw [hsplit]
      exact Nat.add_le_add_left (hlarge n hn) _
    exact_mod_cast hnat
  have hcard : (U.card : ℝ) ≤ Nat.sqrt X := by
    have hsub : U ⊆ Ioc 0 (Nat.sqrt X) := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hprime p (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2⟩
    have hnat : U.card ≤ Nat.sqrt X := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
    exact_mod_cast hnat
  have hsmall := progressionPrimeDivisorMeanLe hQ hN a t U
    (fun p hp => hprime p (mem_filter.mp hp).1)
    (fun p hp => hcopP p (mem_filter.mp hp).1)
  have hNp : 0 < N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have herr : 2 * (Q : ℝ) * (U.card : ℝ) / N ≤
      2 * (Q : ℝ) * (Nat.sqrt X : ℝ) / N :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by positivity)) hNp.le
  calc
    _ ≤ S.mean (fun n => (divisorCount U (n + t) : ℝ) + 1) := S.mean_mono hpoint
    _ = S.mean (fun n => (divisorCount U (n + t) : ℝ)) + 1 := by
      rw [S.mean_add, S.mean_const]
    _ ≤ _ := by linarith

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem progressionRemainderMeanComplement {N x : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (a : Fin Q)
    (inside : Finset ℕ) (t : ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ ⌊x⌋₊ → Nat.Coprime Q p)
    (hsize : ∀ n ∈ residueClassesSample N Q a, 1 ≤ n + t ∧ n + t ≤ ⌊x⌋₊) :
    (naturalAPSample N Q a hQ hN).mean
      (fun n => (remainderCount D inside (n + t) : ℝ)) ≤
        primeSubsetMass (omittedPrimesBelow inside x) +
          2 * (Q : ℝ) * (Nat.sqrt ⌊x⌋₊ : ℝ) / N + 1 := by
  have hsub : (outsideTo D inside ⌊x⌋₊).filter
      (fun p : ℕ => p ≤ Nat.sqrt ⌊x⌋₊) ⊆ omittedPrimesBelow inside x := by
    intro p hp
    obtain ⟨hpX, hprime, _hpD, hpI⟩ := mem_filter.mp (mem_filter.mp hp).1
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hprime⟩, hpI⟩
    have := mem_range.mp hpX
    omega
  have hmass : (∑ p ∈ (outsideTo D inside ⌊x⌋₊).filter
      (fun p : ℕ => p ≤ Nat.sqrt ⌊x⌋₊), (1 : ℝ) / p) ≤
      primeSubsetMass (omittedPrimesBelow inside x) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hcount := progressionRemainderMeanFinite hQ hN a inside t ⌊x⌋₊ hcop hsize
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem natSqrtTripleFloorLe {N : ℝ} (hN : 0 ≤ N) :
    (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ≤ 2 * sqrt N := by
  have hsq : (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ^ 2 ≤ 3 * N :=
    (show (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ^ 2 ≤ (⌊3 * N⌋₊ : ℝ) by
      exact_mod_cast Nat.sqrt_le' ⌊3 * N⌋₊).trans (Nat.floor_le (by positivity))
  have hcut0 : (0 : ℝ) ≤ (Nat.sqrt ⌊3 * N⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.sq_sqrt hN, Real.sqrt_nonneg N]

/-- Paper: prop:positive (Proposition F.32), the actual finite arithmetic-progression remainder.
-/
theorem progressionRemainderMeanTriple {N : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (a : Fin Q)
    (inside : Finset ℕ) (t : ℕ) (ht : (t : ℝ) ≤ N)
    (hcop : ∀ p : ℕ, p.Prime → D < p → Nat.Coprime Q p) :
    (naturalAPSample N Q a hQ hN).mean (fun n => (remainderCount D inside (n + t) : ℝ)) ≤
      primeSubsetMass (omittedPrimesBelow inside (3 * N)) +
        4 * (Q : ℝ) / sqrt N + 1 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hsize : ∀ n ∈ residueClassesSample N Q a,
      1 ≤ n + t ∧ n + t ≤ ⌊3 * N⌋₊ := by
    intro n hn
    have hn' := mem_Ioc.mp (mem_filter.mp hn).1
    have hnupper : (n : ℝ) ≤ 2 * N :=
      (show (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by exact_mod_cast hn'.2).trans
        (Nat.floor_le (by positivity))
    refine ⟨by omega, Nat.le_floor ?_⟩
    push_cast
    linarith
  have hcount := progressionRemainderMeanComplement hQ hN a inside t
    (fun p hp hpD _ _ => hcop p hp hpD) hsize
  have hsqrtp : 0 < sqrt N := sqrt_pos.mpr hNp
  have herr : 2 * (Q : ℝ) * (Nat.sqrt ⌊3 * N⌋₊ : ℝ) / N ≤
      4 * (Q : ℝ) / sqrt N := by
    calc
      _ ≤ 2 * (Q : ℝ) * (2 * sqrt N) / N :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (natSqrtTripleFloorLe hNp.le) (by positivity)) hNp.le
      _ = _ := by
        field_simp [hNp.ne', hsqrtp.ne']
        nlinarith [congrArg (fun x : ℝ => 4 * (Q : ℝ) * x) (sq_sqrt hNp.le)]
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.naturalAPMeanEqProgression
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.progressionDivisorMeanLe
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.progressionPrimeDivisorMeanLe
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.progressionRemainderMeanFinite
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.progressionRemainderMeanComplement
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.natSqrtTripleFloorLe
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.progressionRemainderMeanTriple
