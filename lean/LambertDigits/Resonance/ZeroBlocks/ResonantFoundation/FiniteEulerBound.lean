import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.MultiplicativeProfile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailMean

/-!
# A fully finite reciprocal-mass bound for the repeated-prime profile

Every positive integer at most X divides X!. Expanding a multiplicative
divisor sum of X! therefore bounds the desired prefix by a finite Euler
product. Its local geometric remainder and its reciprocal-square prime sum
are bounded explicitly; no asymptotic prime theorem is used.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

private theorem repeated_majorant_hasSum {C x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun v : ℕ => if v = 0 then 1 else if v = 1 then 0 else C * x ^ v)
      (1 + C * x ^ 2 / (1 - x)) := by
  let f : ℕ → ℝ := fun v => if v = 0 then 1 else if v = 1 then 0 else C * x ^ v
  have hg := hasSum_geometric_of_norm_lt_one (ξ := x)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1)
  have ht : HasSum (fun q : ℕ => f (q + 2)) (C * x ^ 2 / (1 - x)) := by
    convert! hg.mul_left (C * x ^ 2) using 1
    · ext q
      simp only [f, show q + 2 ≠ 0 by omega, if_false, show q + 2 ≠ 1 by omega,
        pow_add]
      ring
  have hh := ht.sum_range_add
  simpa [f, sum_range_succ] using hh

theorem repeated_local_sum_le (W : ℕ → ℝ) (_hW : ∀ v, 0 ≤ W v)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2)
    (hbound : ∀ v, 2 ≤ v → W v ≤ C * r ^ v)
    {p : ℕ} (hp : p.Prime) (V : ℕ) :
    (∑ v ∈ range V, reciprocalAF (repeatedAF W) (p ^ v)) ≤ 1 + 9 * C / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : 0 ≤ r / (p : ℝ) := div_nonneg hr0 hp0.le
  have hx : r / (p : ℝ) ≤ 3 / 4 := by
    apply (div_le_iff₀ hp0).mpr
    linarith
  have hx1 : r / (p : ℝ) < 1 := by linarith
  have hm := repeated_majorant_hasSum (C := C) hx0 hx1
  have hpoint (v : ℕ) : reciprocalAF (repeatedAF W) (p ^ v) ≤
      if v = 0 then 1 else if v = 1 then 0 else C * (r / (p : ℝ)) ^ v := by
    rw [reciprocalAF_apply, repeatedAF_prime_pow W hp, Nat.cast_pow]
    by_cases hv0 : v = 0
    · simp [hv0, repeatedWeight]
    by_cases hv1 : v = 1
    · simp [hv1, repeatedWeight]
    simp only [repeatedWeight, if_neg hv0, if_neg hv1]
    have hh := div_le_div_of_nonneg_right (hbound v (by omega))
      (show 0 ≤ (p : ℝ) ^ v by positivity)
    simpa only [div_pow, mul_div_assoc] using hh
  have hmajor0 (v : ℕ) :
      0 ≤ (if v = 0 then (1 : ℝ) else if v = 1 then 0 else C * (r / (p : ℝ)) ^ v) := by
    split_ifs <;> positivity
  have hsum := (sum_le_sum (fun v hv => hpoint v)).trans
    (hm.summable.sum_le_tsum (range V) (fun v hv => hmajor0 v))
  rw [hm.tsum_eq] at hsum
  have hden : 0 < 1 - r / (p : ℝ) := by linarith
  have hg : (r / (p : ℝ)) ^ 2 / (1 - r / (p : ℝ)) ≤ 9 / (p : ℝ) ^ 2 := by
    apply (div_le_iff₀ hden).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show (0 : ℝ) < (p : ℝ) ^ 2 by positivity)).mpr
    have heq : (r / (p : ℝ)) ^ 2 * (p : ℝ) ^ 2 = r ^ 2 := by field_simp
    rw [heq]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hg hC
  have hgeom : C * (r / (p : ℝ)) ^ 2 / (1 - r / (p : ℝ)) ≤ 9 * C / (p : ℝ) ^ 2 := by
    simpa only [← mul_div_assoc, mul_comm C 9] using hmul
  exact hsum.trans (by linarith)

private theorem inv_square_step (k : ℕ) :
    (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  calc
    _ ≤ 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hk1 hk2)
      push_cast
      nlinarith
    _ = _ := by
      field_simp
      push_cast
      ring

private theorem sum_inv_squares_shift_le (K : ℕ) :
    (∑ k ∈ range K, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤
      1 - 1 / ((K + 1 : ℕ) : ℝ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [sum_range_succ]
      have hh := inv_square_step K
      have hsum := add_le_add ih hh
      simp only [Nat.add_assoc, Nat.reduceAdd] at hsum ⊢
      linarith

theorem sum_inv_squares_finset_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
  let K := P.sup id
  let Q := P.image (fun p => p - 2)
  have hQ : Q ⊆ range (K + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpK : p ≤ K := le_sup (f := id) hp
    exact mem_range.mpr (by omega)
  have heq : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) =
      ∑ q ∈ Q, (1 : ℝ) / ((q + 2 : ℕ) : ℝ) ^ 2 := by
    dsimp only [Q]
    rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      rw [Nat.sub_add_cancel (hP p hp)]
    · intro p hp q hq heq
      have hp2 := hP p hp
      have hq2 := hP q hq
      dsimp only at heq
      omega
  rw [heq]
  have hs := sum_le_sum_of_subset_of_nonneg hQ (by intro q hq hn; positivity :
    ∀ q ∈ range (K + 1), q ∉ Q → 0 ≤ (1 : ℝ) / ((q + 2 : ℕ) : ℝ) ^ 2)
  have ht := sum_inv_squares_shift_le (K + 1)
  have hp : (0 : ℝ) ≤ 1 / ((K + 1 + 1 : ℕ) : ℝ) := by positivity
  linarith

theorem repeated_reciprocal_prefix_le_exp (W : ℕ → ℝ) (hW : ∀ v, 0 ≤ W v)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2)
    (hbound : ∀ v, 2 ≤ v → W v ≤ C * r ^ v) (X : ℕ) :
    (∑ d ∈ Ioc 0 X, repeatedAF W d / (d : ℝ)) ≤ Real.exp (9 * C) := by
  let f := reciprocalAF (repeatedAF W)
  have hf0 : ∀ n, 0 ≤ f n := reciprocalAF_nonneg (repeatedAF_nonneg W hW)
  have hmult : f.IsMultiplicative := reciprocalAF_isMultiplicative (profileAF_isMultiplicative _)
  have hsub : Ioc 0 X ⊆ (X.factorial).divisors := by
    intro d hd
    have hh := mem_Ioc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hh.1 hh.2, Nat.factorial_ne_zero X⟩
  have hstart : (∑ d ∈ Ioc 0 X, repeatedAF W d / (d : ℝ)) ≤
      ∑ d ∈ (X.factorial).divisors, f d := by
    exact sum_le_sum_of_subset_of_nonneg hsub (fun d hd hnot => hf0 d)
  rw [sum_divisors_eq_prime_power_product hmult (Nat.factorial_ne_zero X)] at hstart
  have hprod : (∏ p ∈ (X.factorial).primeFactors,
      ∑ v ∈ range ((X.factorial).factorization p + 1), f (p ^ v)) ≤
      ∏ p ∈ (X.factorial).primeFactors, Real.exp (9 * C / (p : ℝ) ^ 2) := by
    apply prod_le_prod₀
    · intro p hp
      exact sum_nonneg (fun v hv => hf0 _)
    · intro p hp
      have hlocal := repeated_local_sum_le W hW hC hr0 hr hbound
        (Nat.prime_of_mem_primeFactors hp) ((X.factorial).factorization p + 1)
      have he := Real.add_one_le_exp (9 * C / (p : ℝ) ^ 2)
      exact hlocal.trans (by linarith)
  have hsq := sum_inv_squares_finset_le_one (X.factorial).primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  calc
    _ ≤ ∏ p ∈ (X.factorial).primeFactors, Real.exp (9 * C / (p : ℝ) ^ 2) := hstart.trans hprod
    _ = Real.exp (9 * C * ∑ p ∈ (X.factorial).primeFactors, (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ Real.exp (9 * C) := by
      apply Real.exp_le_exp.mpr
      nlinarith

end
end LambertDigits.Digits.Foundation.Resonant
