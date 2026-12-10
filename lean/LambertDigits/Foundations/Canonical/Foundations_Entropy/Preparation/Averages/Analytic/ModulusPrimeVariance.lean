import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ValuationVariance

/-! # Prime divisors of the progression modulus

Part 3 of Proposition separates a deterministic valuation from the residual
valuation of an affine function with invertible slope. The latter is covered by
the unrestricted two-coordinate CRT estimate; a single common cutoff suffices.
-/

open Finset

namespace LambertDigits.Averages

/-- Prime-power divisibility is characterized by the integer's valuation
(Proposition, Part 3).
-/
theorem int_primePow_dvd_iff {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) (a : ℕ) :
    ((p ^ a : ℕ) : ℤ) ∣ n ↔ a ≤ primeValuation p n := by
  rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)]
  rfl

/-- Multiplication by a nonzero natural factor adds its prime valuation
(Proposition, Part 3).
-/
theorem primeValuation_natCast_mul (p d : ℕ) (n : ℤ) (hd : d ≠ 0) (hn : n ≠ 0) :
    primeValuation p ((d : ℤ) * n) = d.factorization p + primeValuation p n := by
  simp only [primeValuation, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.factorization_mul hd (Int.natAbs_ne_zero.mpr hn), Finsupp.add_apply]

/-- If the offset has valuation below that of the modulus, the valuation is
constant on the whole progression (Proposition, Part 3).
-/
theorem primeValuation_affine_of_inactive {p L : ℕ} (hp : p.Prime) (t k : ℤ)
    (ht : t ≠ 0) (hn : (L : ℤ) * k + t ≠ 0)
    (hinactive : ¬ ((p ^ L.factorization p : ℕ) : ℤ) ∣ t) :
    primeValuation p ((L : ℤ) * k + t) = primeValuation p t := by
  have hv : primeValuation p t < L.factorization p :=
    lt_of_not_ge (fun h => hinactive ((int_primePow_dvd_iff hp ht _).mpr h))
  have hpowL : p ^ (primeValuation p t + 1) ∣ L :=
    (pow_dvd_pow p hv).trans (Nat.ordProj_dvd L p)
  have hpowL' : ((p ^ (primeValuation p t + 1) : ℕ) : ℤ) ∣ (L : ℤ) := by
    exact_mod_cast hpowL
  have hpowK := dvd_mul_of_dvd_left hpowL' k
  have hstep : ((p ^ primeValuation p t : ℕ) : ℤ) ∣
      ((p ^ (primeValuation p t + 1) : ℕ) : ℤ) := by
    exact_mod_cast (pow_dvd_pow p (Nat.le_succ (primeValuation p t)))
  have hbaseK := hstep.trans hpowK
  have hbase := (int_primePow_dvd_iff hp hn _).mp
    (dvd_add hbaseK ((int_primePow_dvd_iff hp ht _).mpr le_rfl))
  have hupper : ¬ primeValuation p t + 1 ≤ primeValuation p ((L : ℤ) * k + t) := by
    intro h
    have hsum := (int_primePow_dvd_iff hp hn _).mpr h
    have htdiv : ((p ^ (primeValuation p t + 1) : ℕ) : ℤ) ∣ t :=
      (dvd_add_right hpowK).mp hsum
    have := (int_primePow_dvd_iff hp ht _).mp htdiv
    omega
  omega

/-- The affine residual after removing the modulus's complete prime power
(Proposition, Part 3).
-/
noncomputable def residualAffine (p L : ℕ) (t k : ℤ) : ℤ :=
  (ordCompl[p] L : ℤ) * k + t / (p ^ L.factorization p : ℕ)

/-- On an active prime, the original affine value is its extracted prime power
times the residual affine value (Proposition, Part 3).
-/
theorem affine_eq_primePow_mul_residual (p L : ℕ) (t k : ℤ)
    (hactive : ((p ^ L.factorization p : ℕ) : ℤ) ∣ t) :
    (L : ℤ) * k + t = (p ^ L.factorization p : ℕ) * residualAffine p L t k := by
  have hL : (p ^ L.factorization p : ℕ) * (ordCompl[p] L : ℤ) = (L : ℤ) := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self L p
  have ht := Int.mul_ediv_cancel' hactive
  dsimp only [residualAffine]
  rw [mul_add, ← mul_assoc, hL, ht]

/-- A nonzero original affine value has a nonzero active residual
(Proposition, Part 3).
-/
theorem residualAffine_ne_zero (p L : ℕ) (t k : ℤ)
    (hactive : ((p ^ L.factorization p : ℕ) : ℤ) ∣ t)
    (hn : (L : ℤ) * k + t ≠ 0) : residualAffine p L t k ≠ 0 := by
  intro h
  apply hn
  rw [affine_eq_primePow_mul_residual p L t k hactive, h, mul_zero]

/-- The active residual is no larger in absolute value than the original
integer (Proposition, Part 3).
-/
theorem residualAffine_natAbs_le {p L : ℕ} (hp : p.Prime) (t k : ℤ)
    (hactive : ((p ^ L.factorization p : ℕ) : ℤ) ∣ t) :
    (residualAffine p L t k).natAbs ≤ ((L : ℤ) * k + t).natAbs := by
  rw [affine_eq_primePow_mul_residual p L t k hactive, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)

/-- Active valuations split into the fixed modulus valuation and an invertible
residual affine valuation (Proposition, Part 3).
-/
theorem primeValuation_affine_of_active {p L : ℕ} (hp : p.Prime) (t k : ℤ)
    (hactive : ((p ^ L.factorization p : ℕ) : ℤ) ∣ t)
    (hn : (L : ℤ) * k + t ≠ 0) :
    primeValuation p ((L : ℤ) * k + t) =
      L.factorization p + primeValuation p (residualAffine p L t k) := by
  rw [affine_eq_primePow_mul_residual p L t k hactive,
    primeValuation_natCast_mul p _ _ (pow_ne_zero _ hp.ne_zero)
      (residualAffine_ne_zero p L t k hactive hn), Nat.factorization_pow_self hp]

/-- Removing the deterministic part of every prime valuation leaves the sum
over active residual affine valuations (Proposition, Part 3).
-/
theorem sum_primeValuation_affine_eq_residual (P : Finset ℕ) (c : ℕ → ℝ)
    (L : ℕ) (t k : ℤ) (hP : ∀ p ∈ P, p.Prime) (ht : t ≠ 0)
    (hn : (L : ℤ) * k + t ≠ 0) :
    (∑ p ∈ P, c p * (primeValuation p ((L : ℤ) * k + t) : ℝ)) =
      (∑ p ∈ P.filter (fun (p : ℕ) => ((p ^ L.factorization p : ℕ) : ℤ) ∣ t),
        c p * (primeValuation p (residualAffine p L t k) : ℝ)) +
      ∑ p ∈ P, c p * (if ((p ^ L.factorization p : ℕ) : ℤ) ∣ t then
        (L.factorization p : ℝ) else (primeValuation p t : ℝ)) := by
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hactive : ((p ^ L.factorization p : ℕ) : ℤ) ∣ t
  · rw [if_pos hactive, if_pos hactive, primeValuation_affine_of_active (hP p hp) t k
      hactive hn, Nat.cast_add]
    ring
  · rw [if_neg hactive, if_neg hactive, primeValuation_affine_of_inactive (hP p hp) t k
      ht hn hactive, zero_add]

/-- The original modulus-prime valuation sum has the same uniform finite
variance bound as its active residuals. The deterministic part is removed
exactly; neither the error nor the leading constant depends on the offset
(Proposition, Part 3).
-/
theorem variance_modulus_primeValuation_sum_le (lo hi : ℤ) (hlt : lo < hi)
    (P : Finset ℕ) (L : ℕ) (t : ℤ) (c : ℕ → ℝ) (A : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hP : ∀ p ∈ P, p.Prime) (hL : L ≠ 0) (ht : t ≠ 0)
    (hc : ∀ p ∈ P, |c p| ≤ M)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + t ≠ 0)
    (hsize : ∀ k ∈ Ico lo hi, ((L : ℤ) * k + t).natAbs ≤ 2 ^ A) :
    (intervalSample lo hi hlt).variance
        (fun k => ∑ p ∈ P, c p * (primeValuation p ((L : ℤ) * k + t) : ℝ)) ≤
      M ^ 2 * (64 * (∑ p ∈ P, (1 : ℝ) / p) +
        ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) * (A : ℝ) ^ 2 / ((hi : ℝ) - lo)) := by
  let Q := P.filter (fun (p : ℕ) => ((p ^ L.factorization p : ℕ) : ℤ) ∣ t)
  have hQP : Q ⊆ P := filter_subset _ _
  have hv := (intervalSample lo hi hlt).variance_congr
    (fun k hk => sum_primeValuation_affine_eq_residual P c L t k hP ht (hn k hk))
  rw [hv, Sample.variance_add_const]
  have hbound := variance_affine_primeValuation_sum_le lo hi hlt Q
    (fun p => ordCompl[p] L) (fun p => t / (p ^ L.factorization p : ℕ)) c A hM
    (fun p hp => hP p (hQP hp))
    (fun p hp => (Nat.coprime_ordCompl (hP p (hQP hp)) hL).symm)
    (fun p hp => hc p (hQP hp))
    (fun p hp k hk => residualAffine_ne_zero p L t k (mem_filter.mp hp).2 (hn k hk))
    (fun p hp k hk => (residualAffine_natAbs_le (hP p (hQP hp)) t k
      (mem_filter.mp hp).2).trans (hsize k hk))
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
  have hsum : (∑ p ∈ Q, (1 : ℝ) / p) ≤ ∑ p ∈ P, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg hQP fun _ _ _ => by positivity
  have hcard : (Q.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hQP
  have hJ : (0 : ℝ) < (hi : ℝ) - lo := by exact_mod_cast sub_pos.mpr hlt
  gcongr

end LambertDigits.Averages
