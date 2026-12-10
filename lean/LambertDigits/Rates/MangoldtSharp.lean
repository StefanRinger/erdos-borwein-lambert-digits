import LambertDigits.Rates.ChebyshevSharp

/-!
# Explicit logarithmic prime sums

The factorial identity and the sharp elementary Chebyshev bound give
the constants required by the table-free proof of the divisor-density estimate.
-/

noncomputable section
open Finset Real ArithmeticFunction
open PrimeGapNormality.Prime

namespace LambertDigits.Rates

theorem nat_div_cast_lower {N d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hmod := Nat.div_add_mod N d
  have hcast : (N : ℝ) = (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, hmod]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsplit : (N : ℝ) / d = ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) / d := by
    rw [hcast, add_div, mul_div_cancel_left₀ _ hdpos.ne']
  have hlt : ((N % d : ℕ) : ℝ) / d < 1 := by
    rw [div_lt_one hdpos]
    exact_mod_cast Nat.mod_lt N hd
  linarith

/-- The factorial proof of the weighted Mangoldt bound, with its sharp
elementary constant. -/
theorem mangoldtWeightedSum_le_log_add_log_four {N : ℕ} (hN : 0 < N) :
    mertensMangoldtWeightedSum N ≤ Real.log N + Real.log 4 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfac := mertens_log_factorial_eq_sum_vonMangoldt_mul_div N
  have hsum :
      (∑ d ∈ Icc 1 N, vonMangoldt d * ((N : ℝ) / d - 1)) ≤
        ∑ d ∈ Icc 1 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
    apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (nat_div_cast_lower (mem_Icc.mp hd).1)
      vonMangoldt_nonneg
  have hleft :
      (∑ d ∈ Icc 1 N, vonMangoldt d * ((N : ℝ) / d - 1)) =
        (N : ℝ) * mertensMangoldtWeightedSum N - Chebyshev.psi (N : ℝ) := by
    simp_rw [show ∀ d : ℕ, vonMangoldt d * ((N : ℝ) / d - 1) =
      (N : ℝ) * (vonMangoldt d / d) - vonMangoldt d by intro d; ring]
    rw [sum_sub_distrib, ← mul_sum, psi_nat_eq_sum, mertensMangoldtWeightedSum]
  have hfacUpper : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [mertens_log_factorial_eq_sum_log]
    calc
      (∑ n ∈ Icc 1 N, Real.log n) ≤ ∑ n ∈ Icc 1 N, Real.log N := by
        apply sum_le_sum
        intro n hn
        exact Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
          (Nat.cast_le.mpr (mem_Icc.mp hn).2)
      _ = _ := by simp [Nat.card_Icc]
  rw [hleft, ← hfac] at hsum
  have hpsi := psi_nat_le_mul_log_four N
  nlinarith

/-- The exact prime-power decomposition of the reciprocal Mangoldt sum. -/
theorem mangoldtWeightedSum_eq_prime_powers (n : ℕ) :
    mertensMangoldtWeightedSum n =
      ∑ p ∈ n.primesLE, ∑ k ∈ Icc 1 (p.log n), Real.log p / (p : ℝ) ^ k := by
  unfold mertensMangoldtWeightedSum
  calc
    (∑ m ∈ Icc 1 n, vonMangoldt m / m) =
        ∑ m ∈ ((Icc 1 n).filter Nat.Prime).biUnion
          (fun p => (Icc 1 (p.log n)).image (p ^ ·)), vonMangoldt m / m := by
      symm
      apply sum_subset
      · intro q hq
        simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
        obtain ⟨p, ⟨⟨hp0, hpn⟩, hp⟩, k, ⟨hk0, hk⟩, rfl⟩ := hq
        exact ⟨pow_pos hp.pos _, Nat.pow_le_of_le_log (by omega) hk⟩
      · intro x hx hnot
        have hnp : ¬ IsPrimePow x := by
          rintro ⟨p, k, hp, hk, rfl⟩
          have hpp : p.Prime := hp.nat_prime
          have hpn : p ≤ n := (Nat.le_of_dvd (mem_Icc.mp hx).1
            (dvd_pow_self p (by omega))).trans (mem_Icc.mp hx).2
          apply hnot
          simp only [mem_biUnion, mem_filter, mem_Icc, mem_image]
          exact ⟨p, ⟨⟨hpp.one_le, hpn⟩, hpp⟩, k,
            ⟨by omega, Nat.le_log_of_pow_le hpp.one_lt (mem_Icc.mp hx).2⟩, rfl⟩
        rw [vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
    _ = ∑ p ∈ Icc 1 n with p.Prime,
        ∑ q ∈ (Icc 1 (p.log n)).image (p ^ ·), vonMangoldt q / q := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
    _ = ∑ p ∈ n.primesLE, ∑ k ∈ Icc 1 (p.log n),
        vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
      refine sum_congr (Nat.primesLE_eq_filter_Icc_one n).symm fun p hp => ?_
      exact sum_image fun a _ b _ hab =>
        Nat.pow_right_injective (Nat.two_le_of_mem_primesLE hp) hab
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro k hk
      rw [vonMangoldt_apply_pow (Nat.ne_of_gt (mem_Icc.mp hk).1),
        vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp), Nat.cast_pow]

/-- A finite geometric identity in a convenient prime-power form. -/
theorem geometric_reciprocal_Icc {p : ℝ} (hp : 1 < p) (L : ℕ) :
    (∑ k ∈ Icc 1 L, (p ^ k)⁻¹) * (p - 1) = 1 - (p ^ L)⁻¹ := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ L + 1), add_mul, ih, pow_succ]
      have hp0 : p ≠ 0 := by linarith
      field_simp
      ring

/-- The omitted tail of each prime-power geometric sum is small in
terms of the original cutoff. -/
theorem prime_log_tail_le {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    Real.log p / (p - 1 : ℝ) ≤
      (∑ k ∈ Icc 1 (p.log N), Real.log p / (p : ℝ) ^ k) +
        2 * Real.log p / N := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgeom := geometric_reciprocal_Icc (by linarith : (1 : ℝ) < p) (p.log N)
  have hpow : (N : ℝ) < (p : ℝ) ^ (p.log N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self hp.one_lt N
  have hL : (0 : ℝ) < (p : ℝ) ^ p.log N := pow_pos hp0 _
  have htail : ((p : ℝ) ^ p.log N)⁻¹ / (p - 1) ≤ 2 / N := by
    rw [div_le_div_iff₀ hp1 hNR]
    rw [inv_mul_le_iff₀ hL]
    rw [pow_succ] at hpow
    nlinarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hid : Real.log p / (p - 1 : ℝ) =
      (∑ k ∈ Icc 1 (p.log N), Real.log p / (p : ℝ) ^ k) +
        Real.log p * (((p : ℝ) ^ p.log N)⁻¹ / (p - 1)) := by
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum]
    field_simp at hgeom ⊢
    nlinarith [congrArg (fun t : ℝ => Real.log p * t) hgeom]
  rw [hid]
  apply add_le_add le_rfl
  convert mul_le_mul_of_nonneg_left htail hlog using 1 <;> ring

/-- The prime logarithm sum needed for an elementary Mertens product bound. -/
theorem prime_log_div_sub_one_le {N : ℕ} (hN : 0 < N) :
    (∑ p ∈ N.primesLE, Real.log p / (p - 1 : ℝ)) ≤
      Real.log N + 3 * Real.log 4 := by
  have hsum := sum_le_sum (fun p (hp : p ∈ N.primesLE) =>
    prime_log_tail_le hN (Nat.prime_of_mem_primesLE hp))
  rw [sum_add_distrib, ← mangoldtWeightedSum_eq_prime_powers] at hsum
  have htheta : (∑ p ∈ N.primesLE, Real.log p) ≤ Chebyshev.psi (N : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_psi _
  have ht : (∑ p ∈ N.primesLE, 2 * Real.log p / N) ≤ 2 * Real.log 4 := by
    rw [← sum_div, ← mul_sum, div_le_iff₀ (Nat.cast_pos.mpr hN)]
    nlinarith [psi_nat_le_mul_log_four N]
  linarith [mangoldtWeightedSum_le_log_add_log_four hN]

end LambertDigits.Rates
