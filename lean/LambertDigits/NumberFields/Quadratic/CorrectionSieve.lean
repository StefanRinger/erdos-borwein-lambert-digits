import LambertDigits.NumberFields.Quadratic.CorrectionSieveLocal
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveCRT
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit

/-!
# The finite CRT sieve for the chi-four correction support

Only divergence of reciprocal primes congruent to three modulo four is
an input. The residue cardinalities, CRT product, periodic prefix limit,
and the density-zero conclusion are proved here.
-/

noncomputable section

open Filter Finset
open scoped Classical BigOperators Topology

namespace LambertDigits.NumberFields.Quadratic

/-- Every fixed finite collection of forbidden valuation-one events has
the exact CRT product as its natural density. -/
theorem primeAvoidOne_periodic_density (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    let Q := ∏ p ∈ P, p ^ 2
    let R := LambertDigits.Digits.Foundation.Resonant.crtResidueSet P (fun p => p ^ 2)
      primeAvoidOneResidues
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => n % Q ∈ R)) atTop
      (𝓝 (∏ p ∈ P, ((primeAvoidOneResidues p).card : ℝ) / (p : ℝ) ^ 2)) := by
  dsimp only
  let Q := ∏ p ∈ P, p ^ 2
  let R := LambertDigits.Digits.Foundation.Resonant.crtResidueSet P (fun p => p ^ 2)
    primeAvoidOneResidues
  have hs : ∀ p ∈ P, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).ne_zero
  have hQ : 0 < Q := prod_pos (fun p hp => pow_pos (hP p hp).pos _)
  have hpair : Set.Pairwise (↑P : Set ℕ)
      (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (hP p hp) (hP q hq) hpq
  have hRsub : R ⊆ range Q := filter_subset _ _
  have hcard : R.card = ∏ p ∈ P, (primeAvoidOneResidues p).card :=
    LambertDigits.Digits.Foundation.Resonant.card_crtResidueSet P (fun p => p ^ 2)
      primeAvoidOneResidues hs hpair (fun p hp =>
        primeAvoidOneResidues_subset (hP p hp).pos)
  have hfilter (d : DecidablePred (fun n : ℕ => n % Q ∈ R)) :
      @Finset.filter ℕ (fun n => n % Q ∈ R) d (range Q) = R := by
    ext n
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hn, hnr⟩
      simpa only [Nat.mod_eq_of_lt hn] using hnr
    · intro hn
      have hlt := mem_range.mp (hRsub hn)
      exact ⟨hlt, by simpa only [Nat.mod_eq_of_lt hlt] using hn⟩
  have hdensity : LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity (fun n => n % Q ∈ R) Q =
      ∏ p ∈ P, ((primeAvoidOneResidues p).card : ℝ) / (p : ℝ) ^ 2 := by
    rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity, hfilter, hcard]
    simp only [Q, Nat.cast_prod, Nat.cast_pow, prod_div_distrib]
  have ht := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => n % Q ∈ R) hQ (fun n => by simp)
  rw [hdensity] at ht
  exact ht

/-- A coefficient sequence avoiding valuation one at every prime congruent
to three modulo four has support of density zero, assuming only the
reciprocal-prime divergence in its exact finite-set formulation. -/
theorem sparseCoefficientSupport_of_prime_avoidance (u : ℕ → ℤ)
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    (hAvoid : ∀ (p n : ℕ), Nat.Prime p → p % 4 = 3 →
      p ∣ n → ¬ p ^ 2 ∣ n → u n = 0) :
    Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => u n ≠ 0)).card : ℝ) / N)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨P, hP, hsum⟩ := hDiv (-2 * Real.log ε)
  let Q := ∏ p ∈ P, p ^ 2
  let R := LambertDigits.Digits.Foundation.Resonant.crtResidueSet P (fun p => p ^ 2)
    primeAvoidOneResidues
  have hs : ∀ p ∈ P, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero
  have hcover (n : ℕ) (hn : u n ≠ 0) : n % Q ∈ R := by
    apply (LambertDigits.Digits.Foundation.Resonant.mod_mem_crtResidueSet_iff P
      (fun p => p ^ 2) primeAvoidOneResidues hs n).mpr
    intro p hp
    apply (mem_primeAvoidOneResidues_mod_iff (hP p hp).1.pos n).mpr
    by_cases hpn : p ∣ n
    · left
      by_contra hpn2
      exact hn (hAvoid p n (hP p hp).1 (hP p hp).2 hpn hpn2)
    · exact Or.inr hpn
  have hcount (N : ℕ) :
      (((Icc 1 N).filter (fun n => u n ≠ 0)).card : ℝ) / N ≤
        LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => n % Q ∈ R) N := by
    unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnN, hnu⟩ := mem_filter.mp hn
    simp only [mem_filter, mem_Ioc]
    refine ⟨?_, hcover n hnu⟩
    simp only [mem_Icc] at hnN
    omega
  have hsmall : (∏ p ∈ P, ((primeAvoidOneResidues p).card : ℝ) / (p : ℝ) ^ 2) < ε := by
    have hb := primeAvoidOne_product_le_exp P (fun p hp => (hP p hp).1.two_le)
    have hlog : -(1 / 2 : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) < Real.log ε := by
      linarith
    exact hb.trans_lt ((Real.lt_log_iff_exp_lt hε).mp hlog)
  have ht := primeAvoidOne_periodic_density P (fun p hp => (hP p hp).1)
  filter_upwards [ht.eventually (gt_mem_nhds hsmall)] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (hcount N).trans_lt hN

/-- Support inclusion preserves zero natural density. -/
theorem sparseCoefficientSupport_mono {u v : ℕ → ℤ}
    (hv : Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => v n ≠ 0)).card : ℝ) / N)) atTop (𝓝 0))
    (hsub : ∀ n : ℕ, u n ≠ 0 → v n ≠ 0) :
    Tendsto (fun N : ℕ =>
      ((((Icc 1 N).filter (fun n => u n ≠ 0)).card : ℝ) / N)) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => by positivity) (fun N => ?_) hv
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hnN, hnu⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnN, hsub n hnu⟩

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.primeAvoidOneResidues_card
#print axioms LambertDigits.NumberFields.Quadratic.primeAvoidOne_periodic_density
#print axioms LambertDigits.NumberFields.Quadratic.sparseCoefficientSupport_of_prime_avoidance
#print axioms LambertDigits.NumberFields.Quadratic.sparseCoefficientSupport_mono
