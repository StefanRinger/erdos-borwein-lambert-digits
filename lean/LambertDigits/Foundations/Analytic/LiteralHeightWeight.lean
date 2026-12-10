import LambertDigits.Normality.Divergence.ZeroWeightedHeight

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic.LiteralHeightWeight
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, constant, exceptional-prime and full ordinary prime-power terms.
-/
abbrev Index := Unit ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))
/-- Paper: zero:onepoint, a finite prefix index for all printed divisor contributions.
-/
def indices {a : ℕ} (d : MStarDataDiv a) (w E : ℕ) : Finset Index :=
  (univ : Finset Unit).disjSum
    ((d.S₀ ×ˢ Icc 1 (E - 1)).disjSum (w.primesLE ×ˢ Icc 2 (E - 1)))
/-- Paper: zero:onepoint.
-/
def divisor : Index → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl pv) => pv.1 ^ pv.2
  | Sum.inr (Sum.inr pv) => pv.1 ^ pv.2
/-- Paper: zero:onepoint, the ordinary coefficient is the full exponent v.
-/
def coefficient {a : ℕ} (d : MStarDataDiv a) (c : ℕ) : Index → ℝ
  | Sum.inl _ => Real.log d.growthConstant / Real.log (c : ℝ)
  | Sum.inr (Sum.inl _) => Real.log d.K / Real.log (c : ℝ)
  | Sum.inr (Sum.inr pv) => (Real.log d.K / Real.log (c : ℝ)) * pv.2
/-- Paper: zero:onepoint.
-/
def weight {a : ℕ} (d : MStarDataDiv a) (c w E m : ℕ) : ℝ :=
  divisorWeight (indices d w E) divisor (coefficient d c) m
/-- Paper: zero:onepoint.
-/
def mass {a : ℕ} (d : MStarDataDiv a) (c w E : ℕ) : ℝ :=
  divisorWeightMass (indices d w E) divisor (coefficient d c)

/-- Paper: zero:onepoint, all literal divisor coefficients are nonnegative.
-/
theorem coefficient_nonneg {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (i : Index) : 0 ≤ coefficient d c i := by
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))
  have hC := Real.log_nonneg d.one_le_growthConstant
  have hK := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K)
  cases i with
  | inl _ => exact div_nonneg hC hlogc
  | inr i => cases i with
    | inl _ => exact div_nonneg hK hlogc
    | inr pv => exact mul_nonneg (div_nonneg hK hlogc) (Nat.cast_nonneg _)

/-- Paper: zero:onepoint, the actual indexed divisors are positive.
-/
theorem divisor_pos {a : ℕ} (d : MStarDataDiv a) {w E : ℕ} {i : Index}
    (hi : i ∈ indices d w E) : 0 < divisor i := by
  cases i with
  | inl _ => exact Nat.zero_lt_one
  | inr i => cases i with
    | inl pv =>
      have hpv : pv ∈ d.S₀ ×ˢ Icc 1 (E - 1) := by simpa [indices] using hi
      exact pow_pos (d.S₀_prime pv.1 (mem_product.mp hpv).1).pos _
    | inr pv =>
      have hpv : pv ∈ w.primesLE ×ˢ Icc 2 (E - 1) := by simpa [indices] using hi
      exact pow_pos (Nat.prime_of_mem_primesLE (mem_product.mp hpv).1).pos _

/-- Paper: zero:onepoint, every weighted divisor is coprime to every large-window prime.
-/
theorem divisor_coprime {a : ℕ} (d : MStarDataDiv a) {w E p : ℕ}
    (hS : ∀ q ∈ d.S₀, q ≤ w) (hp : p.Prime) (hpw : w < p)
    {i : Index} (hi : i ∈ indices d w E) : Nat.Coprime p (divisor i) := by
  cases i with
  | inl _ => simp [divisor]
  | inr i => cases i with
    | inl qv =>
      have hqv : qv ∈ d.S₀ ×ˢ Icc 1 (E - 1) := by simpa [indices] using hi
      have hq := (mem_product.mp hqv).1
      have hqw := hS qv.1 hq
      exact ((Nat.coprime_primes hp (d.S₀_prime qv.1 hq)).mpr (by omega)).pow_right _
    | inr qv =>
      have hqv : qv ∈ w.primesLE ×ˢ Icc 2 (E - 1) := by simpa [indices] using hi
      obtain ⟨hqw,hq⟩ := Nat.mem_primesLE.mp (mem_product.mp hqv).1
      exact ((Nat.coprime_primes hp hq).mpr (by omega)).pow_right _

/-- Paper: zero:onepoint, exact expansion of the full divisor weight.
-/
theorem weight_eq {a : ℕ} (d : MStarDataDiv a) (c w E m : ℕ) :
    weight d c w E m = Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        ((∑ p ∈ d.S₀, (LambertDigits.Resonance.ZeroBlocks.cappedValuation p E m : ℝ)) +
          ∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (E - 1), if p ^ v ∣ m then (v : ℝ) else 0) := by
  let k : ℝ := Real.log d.K / Real.log (c : ℝ)
  have hlocal (p : ℕ) :
      (∑ v ∈ Icc 1 (E - 1), if p ^ v ∣ m then k else 0) =
        k * (LambertDigits.Resonance.ZeroBlocks.cappedValuation p E m : ℝ) := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, LambertDigits.Resonance.ZeroBlocks.cappedValuation]
    ring
  unfold weight divisorWeight indices
  rw [sum_disjSum, sum_disjSum, sum_product, sum_product]
  simp only [divisor, coefficient, one_dvd, if_true, Fintype.sum_unique]
  change _ + ((∑ p ∈ d.S₀, ∑ v ∈ Icc 1 (E - 1), if p ^ v ∣ m then k else 0) +
    ∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (E - 1), if p ^ v ∣ m then k * (v : ℝ) else 0) = _
  simp_rw [hlocal]
  rw [← mul_sum]
  have ho : (∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (E - 1), if p ^ v ∣ m then k * (v : ℝ) else 0) =
      k * ∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (E - 1), if p ^ v ∣ m then (v : ℝ) else 0 := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro v hv
    split_ifs <;> ring
  rw [ho]
  dsimp [k]
  ring

/-- Paper: zero:onepoint, exact mass of the full exponent-weighted divisor sum.
-/
theorem mass_eq {a : ℕ} (d : MStarDataDiv a) (c w E : ℕ) :
    mass d c w E = Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        ((∑ p ∈ d.S₀, ∑ v ∈ Icc 1 (E - 1), 1 / (p : ℝ) ^ v) +
          ∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (E - 1), (v : ℝ) / (p : ℝ) ^ v) := by
  unfold mass divisorWeightMass indices
  rw [sum_disjSum, sum_disjSum, sum_product, sum_product]
  simp only [divisor, coefficient, Nat.cast_one, div_one, Fintype.sum_unique, Nat.cast_pow]
  simp only [mul_add, mul_sum]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro v hv
    ring
  · apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro v hv
    ring

end LambertDigits.Foundations.Analytic.LiteralHeightWeight
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.coefficient_nonneg
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_pos
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.divisor_coprime
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.weight_eq
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass_eq
