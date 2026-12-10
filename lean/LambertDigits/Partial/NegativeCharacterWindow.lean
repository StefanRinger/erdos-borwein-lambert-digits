import LambertDigits.Partial.NegativeCharacterMismatchBounds
import LambertDigits.Partial.QuadraticPrimeBlocks

/-! # The literal quadratic-character mismatch window

The prime set is exactly J=(exp((log X)^(1/4)),exp((log X)^(2/5))].
Its lower endpoint eventually exceeds the cutoff lambda^A, every fixed
exceptional-prime threshold, and the complete modulus range. Mertens gives
its exact leading reciprocal mass 3 lambda/20.
-/

noncomputable section
open Filter Finset LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the literal prime set
in the auxiliary real window J.
-/
def negativeCharacterBlockPrimes (X : ℝ) : Finset ℕ :=
  (⌊halfMismatchUpper X⌋₊).primesLE.filter
    (fun p : ℕ => LambertDigits.PrimeInputs.smallUpperBound X < (p : ℝ))

/-- Paper: cor:galois-ternary (Corollary G.6), exact real endpoints
and primality of the auxiliary prime block.
-/
theorem negativeCharacterBlockMembership (X : ℝ) (p : ℕ) :
    p ∈ negativeCharacterBlockPrimes X ↔ p.Prime ∧
      LambertDigits.PrimeInputs.smallUpperBound X < (p : ℝ) ∧
      (p : ℝ) ≤ halfMismatchUpper X := by
  constructor
  · intro hp
    obtain ⟨hp', hlo⟩ := mem_filter.mp hp
    obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.mp hp'
    exact ⟨hprime, hlo, (Nat.le_floor_iff' hprime.ne_zero).mp hhi⟩
  · rintro ⟨hprime, hlo, hhi⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff' hprime.ne_zero).mpr hhi, hprime⟩, hlo⟩

/-- Paper: cor:galois-ternary (Corollary G.6), each fixed power of
lambda is eventually below the actual character modulus cutoff. This is
the elementary growth comparison used in the existing prime-distance proof.
-/
theorem negativeCharacterCutoffDominatesLambda (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, lam X ^ A ≤ LambertDigits.PrimeInputs.modulusBound X := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop A (1 / 125)
    (by norm_num : (0 : ℝ) < 1 / 125)).comp LambertDigits.PrimeInputs.lambda_tendsto
  filter_upwards [hlim.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with X hh hl hX
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hl A)).mp hh
  rw [LambertDigits.PrimeInputs.modulusBound, LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX]
  simpa only [one_mul, LambertDigits.Correlation.Natural.lam_eq_lambda] using h

/-- Paper: cor:galois-ternary (Corollary G.6), the auxiliary window
lies inside the exact mismatch window and beyond any fixed exception set.
-/
theorem negativeCharacterBlockEventuallyInside (A B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ negativeCharacterBlockPrimes X,
      p.Prime ∧ lam X ^ A < (p : ℝ) ∧
      (p : ℝ) ≤ halfMismatchUpper X ∧ B < (p : ℝ) := by
  filter_upwards [negativeCharacterCutoffDominatesLambda A,
    LambertDigits.PrimeInputs.small_upper_bound_tendsto.eventually_ge_atTop B,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with X hcut hB hlam hX
  intro p hp
  obtain ⟨hprime, hlo, hhi⟩ := (negativeCharacterBlockMembership X p).mp hp
  exact ⟨hprime, hcut.trans_lt
    ((LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hlam).trans_lt hlo),
    hhi, hB.trans_lt hlo⟩

/-- Paper: cor:galois-ternary (Corollary G.6), all auxiliary-window
primes are uniformly coprime to every actual product modulus m*q.
-/
theorem negativeCharacterBlockEventuallyCoprime {m : ℕ} (hm : 0 < m) :
    ∀ᶠ X : ℝ in atTop,
      1 ≤ Real.log X ^ (1 / 125 : ℝ) ∧
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1 / 125 : ℝ) →
        ∀ p ∈ negativeCharacterBlockPrimes X, p.Coprime (m * q) := by
  filter_upwards [LambertDigits.PrimeInputs.small_upper_bound_tendsto.eventually_ge_atTop (m : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with X hmX hlog hlam hX
  refine ⟨Real.one_le_rpow hlog (by norm_num), ?_⟩
  intro q hq hqX p hp
  obtain ⟨hprime, hlo, _⟩ := (negativeCharacterBlockMembership X p).mp hp
  have hmp : m < p := by exact_mod_cast hmX.trans_lt hlo
  have hqp : q < p := by
    have hQ : Real.log X ^ (1 / 125 : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X :=
      LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hlam
    exact_mod_cast hqX.trans_lt (hQ.trans_lt hlo)
  exact (Nat.coprime_of_lt_prime hm.ne' hmp hprime).mul_right
    (Nat.coprime_of_lt_prime (by omega : q ≠ 0) hqp hprime)

/-- Paper: cor:galois-ternary (Corollary G.6), Mertens on the
literal real window gives reciprocal mass at least 3*lambda/20-1.
-/
theorem negativeCharacterBlockMassLower :
    ∀ᶠ X : ℝ in atTop,
      (3 / 20 : ℝ) * lam X - 1 ≤
        ∑ p ∈ negativeCharacterBlockPrimes X, (1 : ℝ) / p := by
  obtain ⟨Y, _, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  filter_upwards [LambertDigits.PrimeInputs.small_upper_bound_tendsto.eventually_ge_atTop Y,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with X hY hlog hX
  have hab : LambertDigits.PrimeInputs.smallUpperBound X ≤ halfMismatchUpper X := by
    apply Real.exp_le_exp.mpr
    exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  have h := (abs_le.mp (hM _ _ hY hab)).1
  have hid : Real.log (Real.log (halfMismatchUpper X)) -
      Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) = (3 / 20 : ℝ) * lam X := by
    rw [halfMismatchUpper, LambertDigits.PrimeInputs.smallUpperBound,
      LambertDigits.PrimeInputs.log_log_exp_log_rpow hX, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
    change (2 / 5 : ℝ) * lam X - (1 / 4 : ℝ) * lam X = _
    ring
  rw [hid] at h
  have hmass : LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.smallUpperBound X)
      (halfMismatchUpper X) = ∑ p ∈ negativeCharacterBlockPrimes X, (1 : ℝ) / p := by
    simp only [LambertDigits.Arithmetic.Model.primeWindow, negativeCharacterBlockPrimes, one_div]
  rw [hmass] at h
  linarith

end LambertDigits.Partial
