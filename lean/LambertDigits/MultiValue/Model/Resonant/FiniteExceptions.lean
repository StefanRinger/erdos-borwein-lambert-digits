import LambertDigits.MultiValue.Model.Resonant.ExceptionalGeometry
import LambertDigits.MultiValue.Model.Resonant.SmallColumn

/-! # The finite weighted resonant exceptions

The active exponent is genuinely weighted; exceptional prime and core
sets remain the same intrinsic sets. The small branch is summed by
columns with its full actual exponent, avoiding a spurious shift factor.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
namespace ZeroWindow

theorem x2_frequency_le {c R N : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x2 d t) N ≤
      3 * ((f.width t : ℝ) / t + 2) * d.residueHeightMeanBound *
        f.factorialTail d (3 * N) := by
  have hraw := d.model.trueHit_prime_overflow_count_le hc f.w hS (f.upperPrimes d (3 * N))
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => hwz.trans_lt (mem_filter.mp hp).2.2)
    (Ioc 0 f.S) (fun j hj => (mem_Ioc.mp hj).2.trans hSN)
    t 1 (f.width t) (f.Δ + 1) ht
    (d.residueGamma f.w) (d.activeCoreCount f.w f.z)
    (d.upperActiveExponent f.z)
  have hsub : (Ioc N (2 * N)).filter (f.x2 d t) ⊆
      (Ioc N (2 * N)).filter (fun n => ∃ j ∈ Ioc 0 f.S,
        f.Δ + 1 ≤ ((f.upperPrimes d (3 * N)).filter (fun p => p ∣ n + j)).card ∧
          LambertDigits.Digits.Foundation.Resonant.trueHit (t * j) (d.residueGamma f.w (n + j)) 1
            (d.activeCoreCount f.w f.z (n + j)) (d.upperActiveExponent f.z (n + j))
            (f.width t) (d.residueHeight f.w (n + j))) := by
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
  have hcast := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hcard := hcast.trans hraw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
  apply (div_le_div_of_nonneg_right hcard hNr.le).trans_eq
  unfold factorialTail LambertDigits.Normality.Divergence.ZeroWindow.factorialTail legacyWindow
  simp only [Data.residueHeightMeanBound, Data.residueHeight, middlePrimes, upperPrimes, legacyWindow]
  push_cast
  field_simp
  <;> ring

/-- the exact weighted exceptional-event bound.
-/
theorem x3_frequency_le {c R N : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x3 d t) N ≤
      3 * (((f.width t + R * f.Δ : ℕ) : ℝ) / t + 2) *
        d.residueHeightMeanBound * f.rankinTail d η := by
  have hraw := d.model.bufferedHit_core_tail_count_le hc hN f.w hS (f.middlePrimes d)
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2.2)
    (Ioc 0 f.S) (fun j hj => (mem_Ioc.mp hj).2.trans hSN)
    t 1 (f.width t) (R * f.Δ) ht (d.residueGamma f.w)
    (d.activeCoreCount f.w f.z) hη hcut
  have hsub : (Ioc N (2 * N)).filter (f.x3 d t) ⊆
      (Ioc N (2 * N)).filter (fun n => ∃ j ∈ Ioc 0 f.S,
        f.cut < (primeProduct ((f.middlePrimes d).filter (fun p => p ∣ n + j)) : ℝ) ∧
          LambertDigits.Digits.Foundation.Resonant.bufferedHit (t * j) (d.residueGamma f.w (n + j)) 1
            (d.activeCoreCount f.w f.z (n + j)) (f.width t)
            (d.residueHeight f.w (n + j)) (R * f.Δ)) := by
    intro n hn
    obtain ⟨hnI, hreg, j, hj, hhit, hD⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnI, j, hj, ?_, hhit.2⟩
    rw [← f.activeCore_eq d (by have := (mem_Ioc.mp hj).1; omega)]
    exact hD
  simp only [one_mul] at hraw
  have hcast := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hcard := hcast.trans hraw
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
  apply (div_le_div_of_nonneg_right hcard hNr.le).trans_eq
  unfold rankinTail LambertDigits.Normality.Divergence.ZeroWindow.rankinTail legacyWindow
  simp only [Data.residueHeightMeanBound, Data.residueHeight, middlePrimes, upperPrimes, legacyWindow]
  push_cast
  field_simp
  <;> ring

/-- the intrinsic small profile uses the complete
weighted exponent at m=n+j and the unweighted exceptional prime sets.
-/
def smallBadProfile {c R : ℕ} (f : ZeroWindow) (d : Data c R) (t n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S,
    if f.exponent d (n + j) + f.width t + d.residueHeight f.w (n + j) < t * j ∧
      ¬(d.upperActiveCount f.z (n + j) ≤ f.Δ ∧
        (d.activeCore f.w f.z (n + j) : ℝ) ≤ f.cut) then
      ((d.residueUnit f.w (n + j)).natAbs : ℝ) *
        (c : ℝ) ^ f.exponent d (n + j) / (c : ℝ) ^ (t * j)
    else 0

theorem smallBadProfile_nonneg {c R : ℕ} (f : ZeroWindow) (d : Data c R) (t n : ℕ) :
    0 ≤ f.smallBadProfile d t n := by
  unfold smallBadProfile
  apply sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem abs_siteTerm_eq {c R : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 0 < c) (t n j : ℕ) (hj : 0 < j) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : regularSite f.w (n + j)) :
    |siteTerm (c ^ t) d.coeff n j| =
      ((d.residueUnit f.w (n + j)).natAbs : ℝ) *
        (c : ℝ) ^ f.exponent d (n + j) / (c : ℝ) ^ (t * j) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [f.siteTerm_eq d t n j hj hwz hS hreg]
  simp only [abs_div, abs_mul, abs_of_pos (pow_pos hcR _),
    Nat.cast_natAbs, Int.cast_abs]

/-- the signed arithmetic small branch is exactly
the intrinsic weighted profile on regular integers.
-/
theorem smallBadSum_eq_profile {c R : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 0 < c) (t n : ℕ) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : IsRegular f.w f.S n) :
    f.smallBadSum d t n = f.smallBadProfile d t n := by
  unfold smallBadSum smallBadProfile
  apply sum_congr rfl
  intro j hj
  simp only [small, retained]
  split_ifs
  · exact f.abs_siteTerm_eq d hc t n j (mem_Ioc.mp hj).1 hwz hS (hreg j hj)
  · rfl

/-- reversing the actual weighted small sum keeps
the same factorial and Rankin budget, without multiplying by S.
-/
theorem smallBadProfile_mean_le {c R N : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    dyadicMean N (f.smallBadProfile d t) ≤
      3 / (c : ℝ) ^ f.width t * (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have hu (m : ℕ) (_hm : m ∈ Ioc 0 (3 * N)) :
      (d.residueUnit f.w m).natAbs ≤ c ^ d.residueHeight f.w m := by
    have h := d.model.residueHeight_abs_bound hc f.w m
    have h' : ((d.residueUnit f.w m).natAbs : ℝ) ≤ (c : ℝ) ^ d.residueHeight f.w m := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h
    exact_mod_cast h'
  have hr := small_weighted_sum_reversal hSN c t (f.width t) hc ht
    (fun m => (d.residueUnit f.w m).natAbs) (f.exponent d) (d.residueHeight f.w)
    (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut)) hu
  have hb := f.bad_integer_count_le d (show 0 < 3 * N by omega) hη hcut
  have hr' : (∑ n ∈ Ioc N (2 * N), f.smallBadProfile d t n) ≤
    (((Ioc 0 (3 * N)).filter (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut))).card : ℝ) / (c : ℝ) ^ f.width t := by
    simpa only [smallBadProfile] using hr
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := hr'.trans (div_le_div_of_nonneg_right hb (pow_nonneg hcR.le _))
  unfold dyadicMean
  apply (div_le_div_of_nonneg_right hsum hNR.le).trans_eq
  push_cast
  field_simp
  <;> ring

theorem x4_frequency_le {c R N : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x4 d t) N ≤
      12 / (c : ℝ) ^ (t * f.L₀) *
        (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have hc0 : 0 < c := by omega
  have hmono := dyadicFrequency_mono (P := f.x4 d t)
    (Q := fun n => f.threshold c t ≤ f.smallBadProfile d t n)
    (fun n hn => by
      change IsRegular f.w f.S n ∧ f.threshold c t ≤ f.smallBadSum d t n at hn
      rw [f.smallBadSum_eq_profile d hc0 t n hwz hS hn.1] at hn
      exact hn.2) N
  have hm := dyadic_markov N (f.smallBadProfile d t)
    (f.threshold_pos hc0 t) (fun n _ => f.smallBadProfile_nonneg d t n)
  rw [dyadicMean_indicator] at hm
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (fun n => f.threshold c t ≤ f.smallBadProfile d t n) N ≤
    dyadicMean N (f.smallBadProfile d t) / f.threshold c t at hm
  have hb := f.smallBadProfile_mean_le d hc hN hSN t ht hη hcut
  apply (hmono.trans (hm.trans (div_le_div_of_nonneg_right hb
    (f.threshold_pos hc0 t).le))).trans_eq
  unfold threshold width
  rw [Nat.cast_pow, Nat.mul_add, pow_add, ← pow_mul]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  field_simp
  <;> ring

/-- the complete actual finite exception bound.
-/
theorem exceptional_frequency_le {c R N : ℕ} (f : ZeroWindow) (d : Data c R)
    (hc : 2 ≤ c) (hN : 0 < N) (hSN : f.S ≤ N) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (t : ℕ) (ht : 0 < t)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.exceptional d t) N ≤ LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x1 d t) N +
      3 * (((f.L + f.L₀ : ℕ) : ℝ) + (R : ℝ) / t * f.Δ + 6) *
        d.residueHeightMeanBound *
          (f.factorialTail d (3 * N) + f.rankinTail d η) := by
  have h2 := f.x2_frequency_le d hc hN hSN hwz hS t ht
  have h3 := f.x3_frequency_le d hc hN hSN hS t ht hη hcut
  have h4 := f.x4_frequency_le d hc hN hSN hwz hS t ht hη hcut
  have hX := dyadicFrequency_or_le (f.x1 d t)
    (fun n => f.x2 d t n ∨ f.x3 d t n ∨ f.x4 d t n) N
  have h23 := dyadicFrequency_or_le (f.x2 d t)
    (fun n => f.x3 d t n ∨ f.x4 d t n) N
  have h34 := dyadicFrequency_or_le (f.x3 d t) (f.x4 d t) N
  have hH := f.one_le_heightMeanBound d
  have hf := f.factorialTail_nonneg d (3 * N)
  have hk := f.rankinTail_nonneg d η
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hwidth : (f.width t : ℝ) / t = ((f.L + f.L₀ : ℕ) : ℝ) := by
    unfold width
    push_cast
    field_simp
  have hwidth' : ((f.width t + R * f.Δ : ℕ) : ℝ) / t =
      ((f.L + f.L₀ : ℕ) : ℝ) + (R : ℝ) / t * f.Δ := by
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
  have hR : 0 ≤ (R : ℝ) / t * f.Δ := by positivity
  have hL : 0 ≤ ((f.L + f.L₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsumH : 0 ≤ (d.residueHeightMeanBound - 1) *
      (f.factorialTail d (3 * N) + f.rankinTail d η) :=
    mul_nonneg (sub_nonneg.mpr hH) (add_nonneg hf hk)
  have hcross1 : 0 ≤ ((f.L + f.L₀ : ℕ) : ℝ) * d.residueHeightMeanBound *
      f.factorialTail d (3 * N) := by positivity
  have hcross2 : 0 ≤ (R : ℝ) / t * f.Δ * d.residueHeightMeanBound *
      f.factorialTail d (3 * N) := by positivity
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (fun n => f.x1 d t n ∨ f.x2 d t n ∨
    f.x3 d t n ∨ f.x4 d t n) N ≤ _
  nlinarith

#print axioms exceptional_frequency_le
end ZeroWindow
end LambertDigits.MultiValue.Model.Resonant
