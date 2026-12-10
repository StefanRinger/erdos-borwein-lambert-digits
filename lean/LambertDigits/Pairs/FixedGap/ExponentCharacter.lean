import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Pairs.FixedGap.Progressions
import LambertDigits.Binary.EncodingMultiplicative

/-! # The actual normalized exponent character for the fixed-gap estimate -/
noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the literal exponent on any common prime support. -/
theorem exponentSumOverSupport {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h0 : d.S₀ ⊆ S) (hn : n.factorization.support ⊆ S) :
    exponent d n = ∑ p ∈ S, d.e p (n.factorization p) := by
  change (∑ p ∈ d.S₀, d.e p (n.factorization p)) +
    (∑ p ∈ n.factorization.support \ d.S₀, d.e p (n.factorization p)) = _
  have he : (∑ p ∈ n.factorization.support \ d.S₀, d.e p (n.factorization p)) =
      ∑ p ∈ S \ d.S₀, d.e p (n.factorization p) := by
    apply Finset.sum_subset
    · intro p hp
      exact mem_sdiff.mpr ⟨hn (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
    · intro p hp hpn
      have hp0 : p ∉ d.S₀ := (mem_sdiff.mp hp).2
      have hpn' : p ∉ n.factorization.support := by
        intro hh
        exact hpn (mem_sdiff.mpr ⟨hh, hp0⟩)
      rw [Finsupp.notMem_support_iff.mp hpn']
      exact (d.ordinary_zero p (hS p (mem_sdiff.mp hp).1) hp0).1
  rw [he, add_comm, Finset.sum_sdiff h0]

/-- Paper: lem:sg-progressions (Lemma C.2), exceptional zero exponents are retained. -/
theorem exponentCoprimeIdentity {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {m n : ℕ} (h : m.Coprime n) :
    exponent d (m*n) + exponent d 1 = exponent d m + exponent d n := by
  let S := d.S₀ ∪ m.factorization.support ∪ n.factorization.support
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · exact d.S₀_prime p hp
      · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have h0 : d.S₀ ⊆ S := by intro p hp; exact mem_union_left _ (mem_union_left _ hp)
  have hm : m.factorization.support ⊆ S := by
    intro p hp; exact mem_union_left _ (mem_union_right _ hp)
  have hn : n.factorization.support ⊆ S := by
    intro p hp; exact mem_union_right _ hp
  have hmn : (m*n).factorization.support ⊆ S := by
    intro p hp
    have hp' : (m*n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [Nat.factorization_mul_apply_of_coprime h] at hp'
    by_cases hpm : m.factorization p = 0
    · exact hn (Finsupp.mem_support_iff.mpr (by omega))
    · exact hm (Finsupp.mem_support_iff.mpr hpm)
  have h1 : (1 : ℕ).factorization.support ⊆ S := by simp
  rw [exponentSumOverSupport d _ S hS h0 hmn, exponentSumOverSupport d _ S hS h0 h1,
    exponentSumOverSupport d _ S hS h0 hm, exponentSumOverSupport d _ S hS h0 hn,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Nat.factorization_mul_apply_of_coprime h, Nat.factorization_one,
    Finsupp.zero_apply]
  rcases LambertDigits.Binary.FiniteEncoding.factorization_zero_or_zero_of_coprime h p with hm | hn
  · rw [hm, zero_add, add_comm]
  · rw [hn, add_zero]

/-- Paper: lem:sg-progressions (Lemma C.2), the ordinary prime exponent. -/
theorem exponentPrime {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {p : ℕ} (hp : p.Prime) (hS : p ∉ d.S₀) :
    exponent d p = exponent d 1 + t := by
  have hsum : (∑ q ∈ d.S₀, d.e q (p.factorization q)) = ∑ q ∈ d.S₀, d.e q 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqp : q ≠ p := by intro h; exact hS (h ▸ hq)
    simp [hp.factorization, Finsupp.single_apply, hqp, Ne.symm hqp]
  change (∑ q ∈ d.S₀, d.e q (p.factorization q)) +
    (∑ q ∈ p.factorization.support \ d.S₀, d.e q (p.factorization q)) =
    ((∑ q ∈ d.S₀, d.e q ((1 : ℕ).factorization q)) +
      (∑ q ∈ (1 : ℕ).factorization.support \ d.S₀, d.e q ((1 : ℕ).factorization q))) + t
  rw [hsum]
  have hdiff : ({p} : Finset ℕ) \ d.S₀ = {p} := by ext q; simp only [mem_sdiff, mem_singleton]; aesop
  simp [hp.factorization, hdiff, (d.ordinary_one p hp hS).1]

/-- Paper: lem:sg-progressions (Lemma C.2), normalization by the actual E(1). -/
def exponentCharacter {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (θ : ℝ) (n : ℕ) : ℂ :=
  LambertDigits.Correlation.Interface.ePhase (θ * ((exponent d n : ℝ) - (exponent d 1 : ℝ)))

/-- Paper: lem:sg-progressions (Lemma C.2), norm exactly one. -/
theorem exponentCharacterNorm {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (θ : ℝ) (n : ℕ) : ‖exponentCharacter d θ n‖ = 1 :=
  LambertDigits.Collision.norm_ePhase _

/-- Paper: lem:sg-progressions (Lemma C.2), a genuine one-bounded multiplicative function. -/
theorem exponentCharacterMultiplicative {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (θ : ℝ) : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative (exponentCharacter d θ) := by
  refine ⟨fun n => (exponentCharacterNorm d θ n).le, ?_, ?_⟩
  · change LambertDigits.Collision.ePhase (θ * ((exponent d 1 : ℝ) - exponent d 1)) = 1
    simp
  · intro m n hmn
    have he : (exponent d (m*n) : ℝ) + exponent d 1 = exponent d m + exponent d n := by
      exact_mod_cast exponentCoprimeIdentity d hmn
    change LambertDigits.Collision.ePhase _ = LambertDigits.Collision.ePhase _ * LambertDigits.Collision.ePhase _
    rw [← LambertDigits.Collision.ePhase_add]
    congr 1
    have he' := congrArg (fun x : ℝ => θ * x) he
    nlinarith only [he']

/-- Paper: lem:sg-progressions (Lemma C.2), the exact ordinary prime value. -/
theorem exponentCharacterPrime {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (θ : ℝ) {p : ℕ} (hp : p.Prime) (hS : p ∉ d.S₀) :
    exponentCharacter d θ p = LambertDigits.Correlation.Interface.ePhase ((t : ℝ) * θ) := by
  unfold exponentCharacter
  rw [exponentPrime d hp hS, Nat.cast_add]
  congr 1
  ring

/-- Paper: lem:sg-progressions (Lemma C.2), frequency continuity at every integer argument. -/
theorem exponentCharacterContinuous {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (n : ℕ) : Continuous (fun θ : ℝ => exponentCharacter d θ n) :=
  LambertDigits.Collision.continuous_ePhase.comp (continuous_id.mul continuous_const)

/-- Paper: lem:sg-progressions (Lemma C.2), the literal pair character, including negative targets. -/
theorem exponentCharacterPair {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (θ : ℝ) (b n : ℕ) (m : ℤ) :
    LambertDigits.Correlation.Interface.ePhase (θ * ((exponentDifference d b n : ℝ) - (m : ℝ))) =
      LambertDigits.Correlation.Interface.ePhase (-θ * (m : ℝ)) *
        exponentCharacter d θ (n+b) * exponentCharacter d (-θ) n := by
  change LambertDigits.Collision.ePhase _ =
    LambertDigits.Collision.ePhase _ * LambertDigits.Collision.ePhase _ * LambertDigits.Collision.ePhase _
  rw [← LambertDigits.Collision.ePhase_add, ← LambertDigits.Collision.ePhase_add]
  congr 1
  simp only [exponentDifference, Int.cast_sub, Int.cast_natCast]
  ring

/-- Paper: lem:sg-progressions (Lemma C.2), all exceptional primes eventually lie below λ. -/
theorem exponentCharacterFullyActiveEventually {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ θ : ℝ,
      LambertDigits.Correlation.Interface.FullyActive 1 u (exponentCharacter d θ) ((t : ℝ) * θ) := by
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop ((d.S₀.sup id : ℕ) : ℝ)] with u hu
  intro θ p hp hlarge _
  apply exponentCharacterPrime d θ hp
  intro hS
  have hle : (p : ℝ) ≤ (d.S₀.sup id : ℕ) := by
    exact_mod_cast (Finset.le_sup (f := id) hS)
  rw [Real.rpow_one] at hlarge
  linarith

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.exponentCoprimeIdentity
#print axioms LambertDigits.Pairs.FixedGap.exponentCharacterMultiplicative
#print axioms LambertDigits.Pairs.FixedGap.exponentCharacterFullyActiveEventually
