import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.PrimeBlockAbel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The character form of Siegel–Walfisz

The progression statement remains the only input. The sum runs over all
residue classes; the coarser count q in place of φ(q) suffices for the later
logarithmically small modulus range. Nonprimitive characters are included.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

/-- Character-weighted von Mangoldt sum with the SW interval convention. -/
def mangoldtCharSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

/-- Exact decomposition of the character-weighted von Mangoldt sum into residue classes. -/
theorem mangoldtCharSum_eq_residue_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    mangoldtCharSum χ x =
      ∑ a : ZMod q, χ a * (progressionPsi x q a.val : ℂ) := by
  calc
    _ = ∑ a : ZMod q,
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a),
          χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      exact (sum_fiberwise_of_maps_to
        (fun n (_hn : n ∈ Icc 1 ⌊x⌋₊) => mem_univ (n : ZMod q)) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro a _ha
      have hs : (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a) =
          (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a.val % q) := by
        apply filter_congr
        intro n _hn
        rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff']
        simp only [ZMod.val_natCast, Nat.mod_mod]
      rw [hs, progressionPsi, Complex.ofReal_sum, mul_sum]
      apply sum_congr rfl
      intro n hn
      have he : (n : ZMod q) = a := by
        rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff']
        exact (mem_filter.mp hn).2
      rw [he]

/-- The main terms of the progression form sum to exactly the
principal-character main term; nonprimitive characters remain allowed. -/
theorem mangoldtCharSum_sub_main_eq_residue_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    mangoldtCharSum χ x - (if χ = 1 then (x : ℂ) else 0) =
      ∑ a : ZMod q, χ a *
        ((progressionPsi x q a.val - x / (q.totient : ℝ) : ℝ) : ℂ) := by
  rw [mangoldtCharSum_eq_residue_sum]
  simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul]
  by_cases hχ : χ = 1
  · subst χ
    have hs : (∑ a : ZMod q, (1 : DirichletCharacter ℂ q) a) = (q.totient : ℂ) := by
      simpa only [ZMod.card_units_eq_totient] using
        (MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ))
    have hp : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [if_pos rfl, hs]
    push_cast
    congr 1
    field_simp
  · rw [if_neg hχ, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]

/-- Uniform finite error transfer for all characters, with the
principal-character main term explicitly inside the norm. -/
theorem norm_mangoldtCharSum_sub_main_le_of_progressions {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x E : ℝ) (hE : 0 ≤ E)
    (hprog : ∀ a : ℕ, Nat.Coprime a q →
      |progressionPsi x q a - x / (q.totient : ℝ)| ≤ E) :
    ‖mangoldtCharSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ (q : ℝ) * E := by
  rw [mangoldtCharSum_sub_main_eq_residue_sum]
  calc
    _ ≤ ∑ a : ZMod q,
        ‖χ a * ((progressionPsi x q a.val - x / (q.totient : ℝ) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : ZMod q, E := by
      apply sum_le_sum
      intro a _ha
      by_cases hc : Nat.Coprime a.val q
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (χ.norm_le_one _) (hprog a.val hc)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
      · have hnu : ¬ IsUnit a := by
          rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
          exact hc
        simp only [χ.map_nonunit hnu, zero_mul, norm_zero]
        exact hE
    _ = _ := by simp

/-- Purely finite conversion of the progression error into a
nonprincipal-character error. -/
theorem norm_mangoldtCharSum_le_of_progressions {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x E : ℝ) (hE : 0 ≤ E)
    (hprog : ∀ a : ℕ, Nat.Coprime a q →
      |progressionPsi x q a - x / (q.totient : ℝ)| ≤ E) :
    ‖mangoldtCharSum χ x‖ ≤ (q : ℝ) * E := by
  have hzero : (∑ a : ZMod q, χ a) = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have heq : mangoldtCharSum χ x =
      ∑ a : ZMod q, χ a * ((progressionPsi x q a.val - x / (q.totient : ℝ) : ℝ) : ℂ) := by
    rw [mangoldtCharSum_eq_residue_sum]
    simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul, hzero,
      zero_mul, sub_zero]
  rw [heq]
  calc
    _ ≤ ∑ a : ZMod q,
        ‖χ a * ((progressionPsi x q a.val - x / (q.totient : ℝ) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : ZMod q, E := by
      apply sum_le_sum
      intro a _ha
      by_cases hc : Nat.Coprime a.val q
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (χ.norm_le_one _) (hprog a.val hc)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
      · have hnu : ¬ IsUnit a := by
          rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
          exact hc
        simp only [χ.map_nonunit hnu, zero_mul, norm_zero]
        exact hE
    _ = _ := by simp

/-- SW as a character-weighted von Mangoldt bound, uniformly over all
nonprincipal characters of the allowed modulus. -/
theorem siegelWalfisz_mangoldt (hSW : SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖mangoldtCharSum χ x‖ ≤
          (q : ℝ) * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := hSW A hA
  refine ⟨c, C, hc, hC, ?_⟩
  intro x hx q hq hqx χ hχ
  letI : NeZero q := ⟨by omega⟩
  apply norm_mangoldtCharSum_le_of_progressions χ hχ x _
  · positivity
  · intro a ha
    exact hbound x hx q a hq ha hqx

/-- Higher prime powers cost at most the unweighted error ψ−θ, uniformly
in χ. The bound comes from Mathlib, not from an additional literature assumption. -/
theorem norm_mangoldt_char_sum_sub_prime_log_sum_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖mangoldtCharSum χ x - primeLogSum χ x‖ ≤
      2 * Real.sqrt x * Real.log x := by
  have hinterval : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hremainder :
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) =
      Chebyshev.psi x - Chebyshev.theta x := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hinterval, sum_filter]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
        if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
      rw [mangoldtCharSum, prime_log_sum_eq_prime_sum,
        Nat.primesLE_eq_filter_Icc_one, sum_filter, ← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      by_cases hp : n.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp only [hp, if_false, not_false_eq_true, if_true, sub_zero, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (χ.norm_le_one (n : ZMod q))
          (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    _ = Chebyshev.psi x - Chebyshev.theta x := hremainder
    _ ≤ _ := Chebyshev.psi_sub_theta_le hx

/-- Explicit character-weighted prime-logarithm bound from SW in progression form.
In particular, the constants are independent of q and χ. -/
theorem siegel_walfisz_prime_log_sum (hSW : SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖primeLogSum χ x‖ ≤
          (q : ℝ) * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) +
          2 * Real.sqrt x * Real.log x := by
  obtain ⟨c, C, hc, hC, hbound⟩ := siegelWalfisz_mangoldt hSW A hA
  refine ⟨c, C, hc, hC, ?_⟩
  intro x hx q hq hqx χ hχ
  calc
    ‖primeLogSum χ x‖ ≤ ‖mangoldtCharSum χ x‖ +
        ‖mangoldtCharSum χ x - primeLogSum χ x‖ := by
      simpa only [norm_sub_rev, add_comm] using
        norm_le_norm_add_norm_sub (mangoldtCharSum χ x) (primeLogSum χ x)
    _ ≤ _ := add_le_add (hbound x hx q hq hqx χ hχ)
      (norm_mangoldt_char_sum_sub_prime_log_sum_le χ (by linarith))

/-- The explicit θ bound including the principal character. -/
theorem siegel_walfisz_prime_log_sum_all (hSW : SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ χ : DirichletCharacter ℂ q,
        ‖primeLogSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
          (q : ℝ) * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) +
          2 * Real.sqrt x * Real.log x := by
  obtain ⟨c, C, hc, hC, hbound⟩ := hSW A hA
  refine ⟨c, C, hc, hC, ?_⟩
  intro x hx q hq hqx χ
  letI : NeZero q := ⟨by omega⟩
  have hmain : ‖mangoldtCharSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
      (q : ℝ) * (C * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
    apply norm_mangoldtCharSum_sub_main_le_of_progressions χ x _ (by positivity)
    intro a ha
    exact hbound x hx q a hq ha hqx
  calc
    _ ≤ ‖mangoldtCharSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ +
        ‖mangoldtCharSum χ x - primeLogSum χ x‖ := by
      have he : primeLogSum χ x - (if χ = 1 then (x : ℂ) else 0) =
          (mangoldtCharSum χ x - (if χ = 1 then (x : ℂ) else 0)) -
          (mangoldtCharSum χ x - primeLogSum χ x) := by ring
      rw [he]
      exact norm_sub_le _ _
    _ ≤ _ := add_le_add hmain (norm_mangoldt_char_sum_sub_prime_log_sum_le χ (by linarith))

#print axioms siegel_walfisz_prime_log_sum_all
#print axioms norm_mangoldt_char_sum_sub_prime_log_sum_le

end LambertDigits.PrimeInputs
