import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APDivisibility
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMean

/-!
# Actual small-prime residuals beyond the AP modulus valuation

If E=v_p(Q), then gcd(Q,p^(E+r))=p^E. The genuine AP event therefore has
probability at most p^(-r)+2/card(AP), including residue classes saturated
at their recorded cap. Summing only to the internally derived logarithmic
cap bounds the actual unbounded natural residual v_p(n+offset)-E. No
fixed finite alphabet or assumed residual mean is substituted for it.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

theorem gcd_prime_power_add_factorization {Q p : ℕ} (hQ : Q ≠ 0) (hp : p.Prime) (r : ℕ) :
    Nat.gcd Q (p^(Q.factorization p+r)) = p^Q.factorization p := by
  apply Nat.dvd_antisymm
  · obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
      (Nat.gcd_dvd_right Q (p^(Q.factorization p+r)))
    have hdiv : p^j ∣ Q := hj ▸ Nat.gcd_dvd_left Q (p^(Q.factorization p+r))
    have hjle := (hp.pow_dvd_iff_le_factorization hQ).mp hdiv
    rw [hj]
    exact pow_dvd_pow p hjle
  · exact Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hQ).mpr le_rfl)
      (pow_dvd_pow p (Nat.le_add_right _ _))

/-- The tail is measured in the actual arithmetic class, with the true
modulus valuation. The bound also applies when compatibility fails. -/
theorem ap_smallPrimePowerTail_le {N Q p : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (hp : p.Prime) (a offset r : ℕ) :
    (apSample N Q a hQ hN).arithmeticDivisibilityMass (fun n => n+offset)
      (p^(Q.factorization p+r)) ≤
      1/(p : ℝ)^r+2/(apClass N Q a).card := by
  have hh := apSample_arithmeticDivisibilityMass_le hQ hN
    (pow_pos hp.pos (Q.factorization p+r)) a offset
  rw [gcd_prime_power_add_factorization hQ.ne' hp] at hh
  have hratio : ((p^Q.factorization p : ℕ) : ℝ)/
      ((p^(Q.factorization p+r) : ℕ) : ℝ) = 1/(p : ℝ)^r := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_add]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  rw [hratio] at hh
  exact hh

theorem nat_residual_eq_tail_sum (v E L : ℕ) (hv : v ≤ L) :
    v-E = ∑ r ∈ Icc 1 L, if E+r ≤ v then 1 else 0 := by
  rw [← card_filter]
  have he : (Icc 1 L).filter (fun r => E+r ≤ v) = Icc 1 (v-E) := by
    ext r
    simp only [mem_filter, mem_Icc]
    omega
  rw [he, Nat.card_Icc]
  omega

theorem finite_reciprocal_geometric_le {p : ℕ} (hp : p.Prime) (L : ℕ) :
    (∑ r ∈ Icc 1 L, 1/(p : ℝ)^r) ≤ 1/((p : ℝ)-1) := by
  have hset : Icc 1 L = Ico 1 (L+1) := by
    ext r
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset]
  simp_rw [one_div, ← inv_pow]
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh := geom_sum_Ico_le_of_lt_one (m := 1) (n := L+1)
    (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hpr)
  have he : (p : ℝ)⁻¹^1/(1-(p : ℝ)⁻¹) = ((p : ℝ)-1)⁻¹ := by
    have hm : (p : ℝ)-1 ≠ 0 := by linarith
    field_simp
  exact hh.trans_eq he

/-- An exact finite expansion of the actual natural residual. The bound
L restricts only the support proof, not the codomain of the residual. -/
theorem Sample.valuationResidualExpectation_eq_tail_sum {Ω : Type*} (S : Sample Ω)
    (f : Ω → ℕ) {p : ℕ} (hp : p.Prime) (E L : ℕ)
    (hn : ∀ ω ∈ S.s, f ω ≠ 0)
    (hcap : ∀ ω ∈ S.s, (f ω).factorization p ≤ L) :
    S.expectation (fun ω => (((f ω).factorization p-E : ℕ) : ℝ)) =
      ∑ r ∈ Icc 1 L, S.arithmeticDivisibilityMass f (p^(E+r)) := by
  have hpoint : ∀ ω ∈ S.s,
      (((f ω).factorization p-E : ℕ) : ℝ) =
        ∑ r ∈ Icc 1 L, if p^(E+r) ∣ f ω then (1 : ℝ) else 0 := by
    intro ω hω
    simp_rw [hp.pow_dvd_iff_le_factorization (hn ω hω)]
    exact_mod_cast nat_residual_eq_tail_sum ((f ω).factorization p) E L (hcap ω hω)
  calc
    _ = S.expectation (fun ω => ∑ r ∈ Icc 1 L,
        if p^(E+r) ∣ f ω then (1 : ℝ) else 0) := by
      unfold Sample.expectation
      apply sum_congr rfl
      intro ω hω
      dsimp only
      rw [hpoint ω hω]
    _ = _ := by
      rw [S.expectation_finset_sum_exact]
      exact sum_congr rfl fun r _ => (S.arithmeticDivisibilityMass_eq_indicator f (p^(E+r))).symm

/-- The true unbounded residual has a uniform finite AP first moment. -/
theorem ap_valuationResidualExpectation_le {N Q p : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (hp : p.Prime) (a offset X : ℕ)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    (apSample N Q a hQ hN).expectation (fun n =>
      (((n+offset).factorization p-Q.factorization p : ℕ) : ℝ)) ≤
      1/((p : ℝ)-1)+2*(Nat.log 2 X : ℝ)/(apClass N Q a).card := by
  let S := apSample N Q a hQ hN
  have hn : ∀ n ∈ S.s, n+offset ≠ 0 := by
    intro n hn
    change n ∈ apClass N Q a at hn
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hcap : ∀ n ∈ S.s, (n+offset).factorization p ≤ Nat.log 2 X :=
    fun n hn' => factorization_le_log_two hp (hn n hn') (hX n hn')
  rw [S.valuationResidualExpectation_eq_tail_sum (fun n => n+offset) hp
    (Q.factorization p) (Nat.log 2 X) hn hcap]
  have hh := sum_le_sum (s := Icc 1 (Nat.log 2 X))
    (fun r _ => ap_smallPrimePowerTail_le hQ hN hp a offset r)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hh
  calc
    _ ≤ (∑ r ∈ Icc 1 (Nat.log 2 X), 1/(p : ℝ)^r)+
        (Nat.log 2 X : ℝ)*(2/(apClass N Q a).card) := hh
    _ ≤ 1/((p : ℝ)-1)+(Nat.log 2 X : ℝ)*(2/(apClass N Q a).card) :=
      add_le_add (finite_reciprocal_geometric_le hp _) le_rfl
    _ = _ := by ring

theorem ap_affineDyadicValuationResidualExpectation_le {N Q p : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (hp : p.Prime) (a offset : ℕ) (hoffset : offset ≤ N) :
    (apSample N Q a hQ hN).expectation (fun n =>
      (((n+offset).factorization p-Q.factorization p : ℕ) : ℝ)) ≤
      1/((p : ℝ)-1)+2*(Nat.log 2 (3*N) : ℝ)/(apClass N Q a).card := by
  apply ap_valuationResidualExpectation_le hQ hN hp a offset (3*N)
  intro n hn
  have hi := mem_Ioc.mp (mem_filter.mp hn).1
  omega

end
end LambertDigits.Digits.Foundation.EntropyTransfer
