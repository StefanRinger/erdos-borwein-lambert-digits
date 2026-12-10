import LambertDigits.Resonance.ZeroBlocks.SieveParameter

/-! # The exact relative sieve constant in the resonant proof -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Sieve.RelativeSieve

/-- Paper: lem:zero:laws (Lemma F.23). The printed relative error at sieve degree 60k.
-/
def literalSieveEpsilon (k : ℕ) : ℝ :=
  4 * Real.exp (4 * (k : ℝ)) * (Real.exp 1 / 30) ^ (60 * k)

/-- Paper: lem:zero:laws (Lemma F.23). The exact relative error is nonnegative.
-/
theorem literalSieveEpsilon_nonneg (k : ℕ) : 0 ≤ literalSieveEpsilon k := by
  unfold literalSieveEpsilon
  positivity

/-- Paper: lem:zero:laws (Lemma F.23). Exact specialization of the proved sieve constant.
-/
theorem literalSieveEpsilon_eq {k : ℕ} (hk : 1 ≤ k) :
    literalSieveEpsilon k = sieveEpsilon (2 * k) (60 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  unfold literalSieveEpsilon sieveEpsilon
  push_cast
  have hr : Real.exp 1 * (2 * (k : ℝ)) / (60 * (k : ℝ)) = Real.exp 1 / 30 := by
    field_simp
    <;> ring
  rw [hr]
  congr 2
  ring

/-- Paper: lem:zero:laws (Lemma F.23). The printed error retains the stated exponential upper bound.
-/
theorem literalSieveEpsilon_le_exp {k : ℕ} (hk : 1 ≤ k) :
    literalSieveEpsilon k ≤ Real.exp (-100 * (k : ℝ)) := by
  rw [literalSieveEpsilon_eq hk]
  exact resonance_sieve_epsilon hk le_rfl

/-- Paper: lem:zero:laws (Lemma F.23). The exact uniform error dominates every rank m≤2k.
-/
theorem sieveEpsilon_le_literal {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k) :
    sieveEpsilon m (60 * k) ≤ literalSieveEpsilon k := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hm' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hm
  have hratio : Real.exp 1 * (m : ℝ) / (60 * k) ≤ Real.exp 1 / 30 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 60 * k)).mpr
    have hh := mul_le_mul_of_nonneg_left hm' (Real.exp_nonneg 1)
    nlinarith
  unfold sieveEpsilon literalSieveEpsilon
  push_cast
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by positivity)

/-- Paper: lem:zero:laws (Lemma F.23). The printed error is at most one.
-/
theorem literalSieveEpsilon_le_one {k : ℕ} (hk : 1 ≤ k) :
    literalSieveEpsilon k ≤ 1 :=
  (literalSieveEpsilon_le_exp hk).trans (Real.exp_le_one_iff.mpr (by
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]))

#check literalSieveEpsilon
#check literalSieveEpsilon_nonneg
#check literalSieveEpsilon_eq
#check literalSieveEpsilon_le_exp
#check sieveEpsilon_le_literal
#check literalSieveEpsilon_le_one
#print axioms literalSieveEpsilon
#print axioms literalSieveEpsilon_nonneg
#print axioms literalSieveEpsilon_eq
#print axioms literalSieveEpsilon_le_exp
#print axioms sieveEpsilon_le_literal
#print axioms literalSieveEpsilon_le_one

end LambertDigits.Normality.Divergence
