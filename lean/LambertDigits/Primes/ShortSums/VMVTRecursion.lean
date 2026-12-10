import LambertDigits.Primes.ShortSums.VMVTTrivial
import LambertDigits.Primes.ShortSums.VMVTExponents

/-!
# Quantitative resolution of the classical moment recursion

The combinatorial one-step theorem remains named `classicalMomentRecursion`.
The calculations established here keep the degree loss explicit.
-/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- The diagonal base fits the proposed uniform coefficient. -/
theorem vmvt_base_bound {A k N : ℕ} (hA : 1 ≤ A) (hk : 2 ≤ k) :
    (vinogradovCount k k N : ℝ) ≤
      (k : ℝ) ^ (A * k ^ 2) * (N : ℝ) ^ vmvtExponent k 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have he : k ≤ A * k ^ 2 := by nlinarith
  have hkp : (k : ℝ) ^ k ≤ (k : ℝ) ^ (A * k ^ 2) := pow_le_pow_right₀ hk1 he
  have hcount : (vinogradovCount k k N : ℝ) ≤ (k.factorial : ℝ) * (N : ℝ) ^ k := by
    exact_mod_cast vinogradovCount_self_le k N
  rw [vmvtExponent_one hk, Real.rpow_natCast]
  exact hcount.trans (mul_le_mul_of_nonneg_right (hf.trans hkp) (by positivity))

/-- Small N is absorbed using the Bernoulli lower bound E_r≥rk. -/
theorem vmvt_small_bound {A C k r N : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hCA : C ≤ A)
    (hsmall : (N : ℝ) ≤ (k : ℝ) ^ (C * k)) :
    (vinogradovCount (r * k) k N : ℝ) ≤
      (k : ℝ) ^ (A * r * k ^ 2) * (N : ℝ) ^ vmvtExponent k r := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have he := (vmvtExponent_bounds hk hr).1
  have hcount : (vinogradovCount (r * k) k N : ℝ) ≤ (N : ℝ) ^ (2 * (r * k)) := by
    exact_mod_cast vinogradovCount_le_trivial (r * k) k N
  have hpow : (N : ℝ) ^ (r * k) ≤ (k : ℝ) ^ (A * r * k ^ 2) := by
    calc
      _ ≤ ((k : ℝ) ^ (C * k)) ^ (r * k) := pow_le_pow_left₀ (by positivity) hsmall _
      _ = (k : ℝ) ^ (C * r * k ^ 2) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hk1 (by gcongr)
  calc
    _ ≤ (N : ℝ) ^ (2 * (r * k)) := hcount
    _ = (N : ℝ) ^ ((2 * (r * k) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (N : ℝ) ^ ((r * k : ℕ) + vmvtExponent k r) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    _ = (N : ℝ) ^ (r * k) * (N : ℝ) ^ vmvtExponent k r := by
      rw [Real.rpow_add hN0, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)

/-- The collision-dominated branch is absorbed by the same coefficient. -/
theorem vmvt_collision_bound {A k r N : ℕ}
    (hA : 3 ≤ A) (hk : 2 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hcollision : (vinogradovCount (r * k) k N : ℝ) ≤
      (4 * (k : ℝ) ^ (4 : ℕ)) ^ (r * k)) :
    (vinogradovCount (r * k) k N : ℝ) ≤
      (k : ℝ) ^ (A * r * k ^ 2) * (N : ℝ) ^ vmvtExponent k r := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hfour : (4 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
  have hpow : (4 * (k : ℝ) ^ (4 : ℕ)) ^ (r * k) ≤
      (k : ℝ) ^ (A * r * k ^ 2) := by
    calc
      _ ≤ ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (4 : ℕ)) ^ (r * k) := by gcongr
      _ = (k : ℝ) ^ (6 * r * k) := by rw [← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hk1 (by
        have hAK : 6 ≤ A * k := by nlinarith
        have hh := Nat.mul_le_mul_right (r * k) hAK
        convert hh using 1 <;> ring)
  have he0 : 0 ≤ vmvtExponent k r :=
    (show (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) by positivity).trans (vmvtExponent_bounds hk hr).1
  have hpower : 1 ≤ (N : ℝ) ^ vmvtExponent k r := Real.one_le_rpow hN1 he0
  exact (hcollision.trans hpow).trans (le_mul_of_one_le_right (by positivity) hpower)

/-- Coefficient cost for one prime-conditioning step, with p≤16 N^(1/k). -/
theorem vmvt_step_coefficient {k : ℕ} (hk : 2 ≤ k) :
    4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * Real.exp 1 *
      (16 : ℝ) ^ (k ^ 2) ≤ (k : ℝ) ^ (8 * k ^ 2) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have h4 : (4 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
  have he : Real.exp 1 ≤ (k : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_three]
  have hf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h16 : (16 : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) := by nlinarith [sq_nonneg ((k : ℝ)^2 - 4)]
  calc
    _ ≤ (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (6 : ℕ) * (k : ℝ) ^ k *
        (k : ℝ) ^ (2 : ℕ) * ((k : ℝ) ^ (4 : ℕ)) ^ (k ^ 2) := by gcongr
    _ = (k : ℝ) ^ (10 + k + 4 * k ^ 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := pow_le_pow_right₀ hk1 (by nlinarith)

#print axioms vmvt_base_bound
#print axioms vmvt_small_bound
#print axioms vmvt_collision_bound
#print axioms vmvt_step_coefficient
end LambertDigits.Primes.ShortSums
