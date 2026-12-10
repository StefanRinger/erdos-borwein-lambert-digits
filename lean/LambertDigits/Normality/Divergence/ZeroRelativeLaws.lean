import LambertDigits.Normality.Divergence.ZeroSieveEpsilon
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.KernelCollection

/-! # Exact relative comparison before active-scale remainder absorption -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Arithmetic.Model.ModelOnePrime LambertDigits.Sieve LambertDigits.Sieve.RelativeSieve

/-- Paper: lem:zero:laws (Lemma F.23). All tested offsets remain distinct modulo every active window prime.
-/
theorem coreOffsetDiameter {T P : Finset ℕ} {S : ℕ} {w : ℝ}
    (hSw : (S : ℝ) < w) (hT : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, w < (p : ℝ)) :
    ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ) := by
  intro p hp i hi j hj
  have hiS : (i : ℝ) ≤ S := by exact_mod_cast hT i hi
  have hjS : (j : ℝ) ≤ S := by exact_mod_cast hT j hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hSp := hSw.trans (hP p hp)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Paper: lem:zero:laws (Lemma F.23). Exact relative sieve constant with the actual arithmetic and full Bernoulli laws.
-/
theorem coreAtomCountRelativeLiteral
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) -
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v| ≤
      (literalSieveEpsilon k / 2) *
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v +
        N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN
  have hlog : 2 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 6) hN
    rw [Real.log_exp] at hh
    linarith
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hcop : ∀ p ∈ P, p.Coprime Q := fun p hp => (hP p hp).2.2.2
  have hdiam := coreOffsetDiameter hSw hTS (fun p hp => (hP p hp).2.1)
  have huNat : 8 * (60 * k) + 16 ≤ u := by omega
  have hu' : (8 * ((60 * k : ℕ) : ℝ) + 16) ≤ u := by exact_mod_cast huNat
  have hupper : z ≤ N ^ ((8 * ((60 * k : ℕ) : ℝ) + 16)⁻¹) := by
    apply hlevel.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hu'
  have heps := sieveEpsilon_le_literal hk hTk
  have heps1 : sieveEpsilon T.card (60 * k) ≤ 1 :=
    heps.trans (literalSieveEpsilon_le_one hk)
  have hwin : ∀ p ∈ patternsProhibitionPrime T P v,
      p.Prime ∧ max (2 * (T.card : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p hp
    have hpP := patterns_prohibition_prime_subset T P v hp
    have hcard : 2 * (T.card : ℝ) ≤ 4 * k := by
      exact_mod_cast (show 2 * T.card ≤ 4 * k by omega)
    refine ⟨hprime p hpP, ?_, (hP p hpP).2.2.1⟩
    exact ((max_le_max_right sieveThreshold hcard).trans hw).trans_lt (hP p hpP).2.1
  have hmod : 0 < Q * patternsCoreNat T P v :=
    Nat.mul_pos hQ (patterns_core_nat_pos T P v hprime)
  have hsieve := sieve_relative N z hN1 hlog hz (60 * k)
    (by exact ⟨30 * k, by omega⟩) T (patternsProhibitionPrime T P v)
    hT (by omega) heps1 hupper hwin (Q * patternsCoreNat T P v) hmod
    (fun p hp => patterns_prohibition_prime_coprime_total_modulus T P v hprime Q hcop p hp)
    (fun p hp => hdiam p (patterns_prohibition_prime_subset T P v hp))
    (patternsClass T P v hprime hv Q hQ hcop s)
  simp only [primeHits, not_exists, not_and] at hsieve
  rw [← patterns_fiber_eq_sieve_sample N T P v hprime hv hdiam Q hQ hcop s,
    Nat.cast_mul, ← zero_product_eq_prohibited_product T P v] at hsieve
  have heps' : sieveEpsilon T.card (60 * k) / 2 ≤ literalSieveEpsilon k / 2 := by
    linarith
  have hX0 : 0 ≤ N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ)) := by positivity
  have hV0 := (zero_product_mem_icc T P (fun p => (hprime p.val p.property).pos) hdiam v).1
  exact hsieve.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps' hX0) hV0) le_rfl)

/-- Paper: lem:zero:laws (Lemma F.23). Exact relative sieve constant with the actual arithmetic and full Bernoulli laws.
-/
theorem coreAtomProbabilityRelativeLiteral
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v| ≤
      (literalSieveEpsilon k / 2) *
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v +
      3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hpos : ∀ p : ↥P, 0 < p.val := fun p => (hprime p.val p.property).pos
  have hdiam := coreOffsetDiameter hSw hTS (fun p hp => (hP p hp).2.1)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := (Real.exp_pos 6).trans_le hN
  have hd : (1 : ℝ) ≤ patternsCoreNat T P v := by
    exact_mod_cast (show 1 ≤ patternsCoreNat T P v from patterns_core_nat_pos T P v hprime)
  have hδ0 : 0 ≤ literalSieveEpsilon k / 2 := div_nonneg (literalSieveEpsilon_nonneg k) (by norm_num)
  have hδ1 : literalSieveEpsilon k / 2 ≤ 1 / 2 := by
    linarith [literalSieveEpsilon_le_one hk]
  have hV := zero_product_mem_icc T P hpos hdiam v
  have hcount := coreAtomCountRelativeLiteral N z w Q k u S T P s hQ hk hu hN hz hlevel
    hw hSw hT hTk hTS hP v hv
  have hh := sieve_error_normalization N Q (patternsCoreNat T P v)
    (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) (probe N Q s).card
    (((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ)
    (zeroProduct (fun p : ↥P => (p.val : ℝ)) v) (literalSieveEpsilon k / 2)
    (N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1))
    hQr hNQ hd hV.1 hV.2 hδ0 hδ1 (sieve_error_six_le N T.card hN) (by simp)
    (sample_card_error_sharp N Q s hN0.le hQ).le hcount
  rw [sieve_error_normalization_power N Q (Real.log N) T.card hN0] at hh
  simp only [arithmetic_prime_patterns_mass,
    reference_mass_eq_v_div_patterns_core_nat T P hpos hdiam v hv]
  exact hh

/-- Paper: lem:zero:laws (Lemma F.23). Exact relative sieve constant with the actual arithmetic and full Bernoulli laws.
-/
theorem smallCoreTestRelativeLiteral
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (F : (↥P → Offset T → ℕ) → ℝ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hcut : ∀ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
      N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v → F v = 0) :
    |(∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
        F v * (arithmeticPrimePatternsLaw N Q T P s hS).mass v) -
      (∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
        F v * (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v)| ≤
      (literalSieveEpsilon k / 2) *
        (∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
          F v * (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  let U := patternsSupport (I := Offset T) (J := ↥P)
  let A := U.filter (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))
  let actual := (arithmeticPrimePatternsLaw N Q T P s hS).mass
  let reference := (referencePrimePatternsLaw T P
    (fun p => (hP p.val p.property).1.pos)).mass
  let R : ℝ := 3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1)
  have hN2 : Real.exp 2 ≤ N :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 6)).trans hN
  have hN0 : 0 < N := (Real.exp_pos 6).trans_le hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg
    ((Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have htruncate (a : (↥P → Offset T → ℕ) → ℝ) :
      (∑ v ∈ A, F v * a v) = ∑ v ∈ U, F v * a v := by
    apply sum_subset (filter_subset _ _)
    intro v hv hvA
    have hbig : N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v := by
      apply lt_of_not_ge
      intro hle
      exact hvA (mem_filter.mpr ⟨hv, hle⟩)
    rw [hcut v hv hbig, zero_mul]
  have hatom (v : ↥P → Offset T → ℕ) (hv : v ∈ A) :
      |actual v - reference v| ≤ (literalSieveEpsilon k / 2) * reference v + R := by
    exact coreAtomProbabilityRelativeLiteral N z w Q k u S T P s hS hQ hk hu hN hNQ hz
      hlevel hw hSw hT hTk hTS hP v
      ((mem_patterns_support_iff v).mp (mem_filter.mp hv).1)
  have hh := weighted_relative_atom_comparison A actual reference F
    (literalSieveEpsilon k / 2) R (fun v _ => hF v) hR hatom
  simp only [htruncate actual, htruncate reference] at hh
  have hcard : (A.card : ℝ) ≤ N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ T.card :=
    small_prime_patterns_card_paper T P (fun p hp => (hP p hp).1) N hN2
  have herror : (A.card : ℝ) * R ≤
      3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
    exact (mul_le_mul_of_nonneg_right hcard hR).trans
      (small_atoms_absolute_error N Q T.card hN2)
  exact hh.trans (add_le_add le_rfl herror)

/-- Paper: lem:zero:laws (Lemma F.23). Exact relative sieve constant with the actual arithmetic and full Bernoulli laws.
-/
theorem bernoulliCoreTestRelativeLiteral
    (N z : ℝ) (w Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hSample : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ (w : ℝ)) (hSw : S < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (F : (↥P → Offset T → ℕ) → ℝ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hcut : ∀ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
      N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v → F v = 0) :
    |(arithmeticPrimePatternsLaw N Q T P s hSample).mean F -
      (primeIndependentBernoulli T P (fun p => (hP p.val p.property).1.pos)).mean F| ≤
        literalSieveEpsilon k *
          (primeIndependentBernoulli T P (fun p => (hP p.val p.property).1.pos)).mean F +
        8 * (k : ℝ) ^ 2 / (w : ℝ) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  have hpos : ∀ p : P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  have hPr : ∀ p ∈ P,
      p.Prime ∧ (w : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q := by
    intro p hp
    exact ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2.1, (hP p hp).2.2⟩
  have hdiam : ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ) := by
    intro p hp i hi j hj
    have hiS : (i : ℝ) ≤ S := by exact_mod_cast hTS i hi
    have hjS : (j : ℝ) ≤ S := by exact_mod_cast hTS j hj
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hSp : (S : ℝ) < p := by exact_mod_cast hSw.trans (hP p hp).2.1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hactual := mean_eq_weighted_sum_of_support
    (arithmeticPrimePatternsLaw N Q T P s hSample) patternsSupport
    (arithmetic_prime_patterns_mass_zero_outside N Q T P s hSample hdiam) F
  have hreference := mean_eq_weighted_sum_of_support
    (referencePrimePatternsLaw T P hpos) patternsSupport
    (reference_prime_patterns_mass_zero_outside T P hpos hdiam) F
  have hrel := smallCoreTestRelativeLiteral N z (w : ℝ) Q k u S T P s hSample
    hQ hk hu hN hNQ hz hlevel hw (by exact_mod_cast hSw) hT hTk hTS hPr F hF hcut
  rw [← hactual, ← hreference] at hrel
  have hw0 : 0 < w := lt_of_le_of_lt (Nat.zero_le S) hSw
  have htv := prime_reference_bernoulli_test_le T P hpos hdiam hw0
    (fun p hp => (hP p hp).2.1) F hF
  have hε0 : 0 ≤ literalSieveEpsilon k / 2 := div_nonneg (literalSieveEpsilon_nonneg k) (by norm_num)
  have hε1 : literalSieveEpsilon k / 2 ≤ 1 := by
    linarith [literalSieveEpsilon_le_one hk]
  have hcombined := relative_comparison_after_absolute_transfer hε0 hrel htv
  have hcollision := core_collision_allowance hTk hε1
    (show (0 : ℝ) < w by exact_mod_cast hw0)
  have hmean : 0 ≤ (primeIndependentBernoulli T P hpos).mean F := by
    unfold DiscreteDistribution.mean
    exact tsum_nonneg (fun v => mul_nonneg
      ((primeIndependentBernoulli T P hpos).nonneg v) (hF v).1)
  have hεle : literalSieveEpsilon k / 2 ≤ literalSieveEpsilon k := by
    linarith [literalSieveEpsilon_nonneg k]
  have hmain := mul_le_mul_of_nonneg_right hεle hmean
  exact hcombined.trans (by linarith)

#check @coreOffsetDiameter
#print axioms coreOffsetDiameter
#check @coreAtomCountRelativeLiteral
#print axioms coreAtomCountRelativeLiteral
#check @coreAtomProbabilityRelativeLiteral
#print axioms coreAtomProbabilityRelativeLiteral
#check @smallCoreTestRelativeLiteral
#print axioms smallCoreTestRelativeLiteral
#check @bernoulliCoreTestRelativeLiteral
#print axioms bernoulliCoreTestRelativeLiteral

end LambertDigits.Normality.Divergence
